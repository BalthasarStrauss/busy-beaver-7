(* SBC7_2927.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2927) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2927_00 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RE_1RG0RE_1LA0RD_0RB0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2927_01 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RF_0LC0LE_1LD0LG_1RB---_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LF_0RC0RE_1RD0RG_1LB---_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2927_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RF_0LC0LE_1LD0LG_1RB---_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LF_0RC0RE_1RD0RG_1LB---_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2927_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RF_0LC0LE_1LD0LG_1RB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LF_0RC0RE_1RD0RG_1LB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_2927_04 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RF_0LC0LE_1LD1LC_1RB0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LF_0RC0RE_1RD1RC_1LB0LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_2927_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RF_0LC0LE_1LD1LG_1RB0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LF_0RC0RE_1RD1RG_1LB0RC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2927_06 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RF_0LC0LE_1LD1LG_1RB1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LF_0RC0RE_1RD1RG_1LB1LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2927_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RF_0LC0LE_1LD1LG_1RB1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LF_0RC0RE_1RD1RG_1LB1LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2927_08 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RF_0LC0LE_1LD1LG_1RB1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LF_0RC0RE_1RD1RG_1LB1LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_2927_09 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RF_0LG0LE_1LF1LC_0LG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LF_0RG0RE_1RF1RC_0RG1LA_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_2927_10 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RF_0RF0LE_1LF1LC_0LG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LF_0LF0RE_1RF1RC_0RG1LA_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_2927_11 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RF_1LA0LE_1LF1LC_0LG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LF_1RA0RE_1RF1RC_0RG1LA_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2927_12 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RF_1LB0LE_1LD1LG_1RB1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LF_1RB0RE_1RD1RG_1LB1LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_2927_13 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RF_1LB0LE_1LF1LC_0LG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LF_1RB0RE_1RF1RC_0RG1LA_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_2927_14 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RF_1LB0LE_1LF1LC_1LG1RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LF_1RB0RE_1RF1RC_1RG1LA_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.
