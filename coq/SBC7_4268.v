(* SBC7_4268.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4268) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4268_00 : ~halts (TM_from_str "1RB0LG_0LC---_1RE1LD_1LB0LF_0RF1RC_0RG0RE_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_4268_01 : ~halts (TM_from_str "1RB0LG_0LC---_1RF0LD_1LE1LC_0RF0RA_1RG0RB_1LC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_4268_02 : ~halts (TM_from_str "1RB0LG_0LC---_1RF0LD_1LE1LC_0RF0RA_1RG1RF_1LC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_4268_03 : ~halts (TM_from_str "1RB0LG_0LC---_1RF1LD_0RE0LG_1RA1RC_0RE0RD_0RE1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_4268_04 : ~halts (TM_from_str "1RB0LG_0LC---_1RF1LD_0RE0LG_1RA1RC_0RE0RF_0RE1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_4268_05 : ~halts (TM_from_str "1RB0LG_0LC---_1RF1LD_0RE0LG_1RA1RC_0RE0RG_0RE1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4268_06 : ~halts (TM_from_str "1RB0LG_0LC---_1RF1LD_1LE0RE_0LC1RF_0RD0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1LF1RD_1RE0LE_0RC1LF_0LD0RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4268_07 : ~halts (TM_from_str "1RB0LG_0LC---_1RF1LD_1LE1LC_0LC0RA_0RD0LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1LF1RD_1RE1RC_0RC0LA_0LD0RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4268_08 : ~halts (TM_from_str "1RB0LG_0LC---_1RF1LD_1LE1RF_0LC0RA_0RD0LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1LF1RD_1RE1LF_0RC0LA_0LD0RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4268_09 : ~halts (TM_from_str "1RB0LG_0LC---_1RF1LD_1LE1RF_0LC0RA_0RD1LG_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1LF1RD_1RE1LF_0RC0LA_0LD1RG_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4268_10 : ~halts (TM_from_str "1RB0LG_0LC---_1RF1LD_1LE1RF_0LC1RA_0RD1LA_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1LF1RD_1RE1LF_0RC1LA_0LD1RA_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4268_11 : ~halts (TM_from_str "1RB0LG_0LC0LA_---1LD_1LE1LB_1RF0RE_1LG1RE_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RA_---1RD_1RE1RB_1LF0LE_1RG1LE_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4268_12 : ~halts (TM_from_str "1RB0LG_0LC0LA_---1LD_1LE1LB_1RF0RF_0RG1RF_1LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RA_---1RD_1RE1RB_1LF0LF_0LG1LF_1RG1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4268_13 : ~halts (TM_from_str "1RB0LG_0LC0LA_0LF1LD_0RE---_1LG0RC_1RD1LE_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RA_0RF1RD_0LE---_1RG0LC_1LD1RE_0RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_4268_14 : ~halts (TM_from_str "1RB0LG_0LC0LA_0RD1LC_0RF0LE_1LB0RD_1RE1RF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
