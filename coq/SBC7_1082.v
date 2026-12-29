(* SBC7_1082.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1082) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1082_00 : ~halts (TM_from_str "1RB0LA_0LC---_0RD0RB_1LE1RG_0LF0RC_1RC0LA_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1082_01 : ~halts (TM_from_str "1RB0LA_0LC---_0RD0RB_1LE1RG_0LF0RC_1RC0LA_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1082_02 : ~halts (TM_from_str "1RB0LA_0LC---_0RD0RB_1LE1RG_0LF0RC_1RC0LA_0RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1082_03 : ~halts (TM_from_str "1RB0LA_0LC---_0RD0RD_1LE1RG_0LF0RC_1RC0LA_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1082_04 : ~halts (TM_from_str "1RB0LA_0LC---_0RD1LC_0LE1LD_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1082_05 : ~halts (TM_from_str "1RB0LA_0LC---_0RE1LD_0LE1LD_1RE1RF_0RA0RG_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1082_06 : ~halts (TM_from_str "1RB0LA_0LC---_0RG0LD_1RE1LG_0RF0LF_1RA1RC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1082_07 : ~halts (TM_from_str "1RB0LA_0LC---_1LD0LC_1RE0LC_1RF0RF_1RG1LG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_1082_08 : ~halts (TM_from_str "1RB0LA_0LC---_1LD0LC_1RE1LG_1RF0RE_1RG1LE_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1082_09 : ~halts (TM_from_str "1RB0LA_0LC---_1LD0RB_0LE1LD_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1082_10 : ~halts (TM_from_str "1RB0LA_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_0LD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1082_11 : ~halts (TM_from_str "1RB0LA_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_0LD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1082_12 : ~halts (TM_from_str "1RB0LA_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_0LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1082_13 : ~halts (TM_from_str "1RB0LA_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_1LB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1082_14 : ~halts (TM_from_str "1RB0LA_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_1LB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
