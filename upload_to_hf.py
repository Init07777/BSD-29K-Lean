"""
一键上传 `release_hf/` 数据集到 Hugging Face Hub 的辅助脚本。

使用示例：
  python upload_to_hf.py --repo-id <你的HF用户名>/BSD-30K-Lean --token <你的hf_xxx写入Token>

（若已运行过 `hf auth login` 或设置了环境变量 `HF_TOKEN`，可省略 `--token`；
 若在国内网络环境下访问 huggingface.co 较慢，可加 `--mirror` 自动走 hf-mirror.com 镜像上传）
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path


def main():
    ap = argparse.ArgumentParser(description="Upload release_hf dataset folder to Hugging Face Hub")
    ap.add_argument("--repo-id", required=True, help="目标仓库名，例如 yourname/BSD-30K-Lean")
    ap.add_argument("--token", default=None, help="Hugging Face Write Token (hf_...)")
    ap.add_argument("--folder", default="release_hf", help="待上传目录（默认 release_hf）")
    ap.add_argument("--private", action="store_true", help="先创建为私有仓库预览效果（确认无误后可在网页切为 Public）")
    ap.add_argument("--mirror", action="store_true", help="使用 https://hf-mirror.com 端点")
    args = ap.parse_args()

    if args.mirror:
        os.environ["HF_ENDPOINT"] = "https://hf-mirror.com"

    from huggingface_hub import HfApi

    folder = Path(args.folder)
    if not (folder / "README.md").exists():
        raise SystemExit(f"错误：未找到 {folder / 'README.md'}，请确认在项目根目录运行。")

    api = HfApi(token=args.token)
    print(f"[1/2] 正在确认/创建数据集仓库: {args.repo_id} (private={args.private}) ...")
    api.create_repo(
        repo_id=args.repo_id,
        repo_type="dataset",
        private=args.private,
        exist_ok=True,
    )

    print(f"[2/2] 正在上传 {folder.resolve()} 下的全部 Parquet 数据与 Dataset Card ...")
    api.upload_folder(
        repo_id=args.repo_id,
        repo_type="dataset",
        folder_path=str(folder),
        commit_message="Release BSD-Lean multi-task verified theorem proving dataset & BSD-Bench-500",
    )
    print(f"\n上传成功！你的数据集主页：https://huggingface.co/datasets/{args.repo_id}")


if __name__ == "__main__":
    main()
