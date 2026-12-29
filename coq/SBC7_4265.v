(* SBC7_4265.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4265) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4265_00 : ~halts (TM_from_str "1RB0LG_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_0LD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4265_01 : ~halts (TM_from_str "1RB0LG_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_0LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4265_02 : ~halts (TM_from_str "1RB0LG_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_1LB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4265_03 : ~halts (TM_from_str "1RB0LG_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_1LB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4265_04 : ~halts (TM_from_str "1RB0LG_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_1LB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4265_05 : ~halts (TM_from_str "1RB0LG_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_1LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4265_06 : ~halts (TM_from_str "1RB0LG_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_1LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4265_07 : ~halts (TM_from_str "1RB0LG_0LC---_1LE0RD_1RC1RD_0LA1LF_1LG1LA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1RE0LD_1LC1LD_0RA1RF_1RG1RA_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4265_08 : ~halts (TM_from_str "1RB0LG_0LC---_1LE0RD_1RC1RD_0RC1LF_1LG1LA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1RE0LD_1LC1LD_0LC1RF_1RG1RA_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4265_09 : ~halts (TM_from_str "1RB0LG_0LC---_1LE0RD_1RC1RD_1RC1LF_1LG1LA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1RE0LD_1LC1LD_1LC1RF_1RG1RA_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4265_10 : ~halts (TM_from_str "1RB0LG_0LC---_1LE1RD_0RE0LA_0LF0RG_1RG0LG_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_4265_11 : ~halts (TM_from_str "1RB0LG_0LC---_1LE1RD_1RC0RF_0LA1RD_1LE0RA_1LE0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4265_12 : ~halts (TM_from_str "1RB0LG_0LC---_1LF0LD_0LE1LC_1RA0RG_1RE1RF_0RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4265_13 : ~halts (TM_from_str "1RB0LG_0LC---_1LF0RD_1RE0LG_1RF1RD_1LD0RA_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_4265_14 : ~halts (TM_from_str "1RB0LG_0LC---_1LF1LD_1RE0LC_1RA1RF_1RG1RA_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
