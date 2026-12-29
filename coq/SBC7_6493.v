(* SBC7_6493.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6493) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_6493_00 : ~halts (TM_from_str "1RB0RG_0LB1RC_1LD0RE_1RF0RE_1LF0LE_0LC0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1LC_1RD0LE_1LF0LE_1RF0RE_0RC0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_6493_01 : ~halts (TM_from_str "1RB0RG_0LB1RC_1LD1RE_---0LE_0RF1LF_1LA0RG_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6493_02 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD0LD_0RE1LF_1LF1RC_0LC0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6493_03 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD0RA_0RE0LF_1LB---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6493_04 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD0RA_0RE0LF_1LC---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6493_05 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD0RA_0RE0LF_1LF---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6493_06 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD0RA_1RE0LF_0LD---_0LG1LF_1RG1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6493_07 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD0RA_1RE0LF_0LF---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6493_08 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD0RA_1RE0LF_1LD---_0LG1LF_1RG1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6493_09 : ~halts (TM_from_str "1RB0RG_0LC---_0LD0LB_1RE1LF_0RF1LA_1LG1RE_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_0RD0RB_1LE1RF_0LF1RA_1RG1LE_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6493_10 : ~halts (TM_from_str "1RB0RG_0LC---_0LD0LB_1RE1LG_0RF1LA_0RG0LE_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_0RD0RB_1LE1RG_0LF1RA_0LG0RE_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6493_11 : ~halts (TM_from_str "1RB0RG_0LC---_0LD0LB_1RE1LG_0RF1LA_0RG0RG_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_0RD0RB_1LE1RG_0LF1RA_0LG0LG_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6493_12 : ~halts (TM_from_str "1RB0RG_0LC---_0LD0LB_1RE1LG_0RF1LA_0RG1LD_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_0RD0RB_1LE1RG_0LF1RA_0LG1RD_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6493_13 : ~halts (TM_from_str "1RB0RG_0LC---_0LD0LB_1RE1LG_0RF1LA_0RG1RE_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_0RD0RB_1LE1RG_0LF1RA_0LG1LE_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6493_14 : ~halts (TM_from_str "1RB0RG_0LC---_0LD0LB_1RE1LG_0RF1LA_1LE0RG_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_0RD0RB_1LE1RG_0LF1RA_1RE0LG_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
