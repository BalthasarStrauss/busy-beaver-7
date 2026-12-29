(* SBC7_5000.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5000) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_5000_00 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LE0RD_---1RE_0LF1RG_1RA1LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_5000_01 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LE0RD_1LA1RE_0LF1RG_1RA1LC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_5000_02 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LE0RD_1RB1RE_0LF1RG_1RD1LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5000_03 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LF0RD_1RA0RE_0LB0RG_0LD0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5000_04 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LF0RD_1RA0RE_0LB1RG_0LD1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5000_05 : ~halts (TM_from_str "1RB0RB_1LC0RA_0RD1RC_1LE---_1LF0LG_1LG1LE_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_0LD1LC_1RE---_1RF0RG_1RG1RE_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5000_06 : ~halts (TM_from_str "1RB0RB_1LC0RA_0RF0LD_1LE---_1RA0LG_1LD1RB_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_0LF0RD_1RE---_1LA0RG_1RD1LB_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5000_07 : ~halts (TM_from_str "1RB0RB_1LC0RA_0RF0LD_1LE---_1RA0LG_1LD1RB_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_0LF0RD_1RE---_1LA0RG_1RD1LB_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5000_08 : ~halts (TM_from_str "1RB0RB_1LC0RA_0RF0LD_1LE---_1RA0LG_1LD1RB_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_0LF0RD_1RE---_1LA0RG_1RD1LB_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5000_09 : ~halts (TM_from_str "1RB0RB_1LC0RA_0RF0LD_1LE---_1RA0LG_1LD1RB_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_0LF0RD_1RE---_1LA0RG_1RD1LB_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5000_10 : ~halts (TM_from_str "1RB0RB_1LC0RA_0RF0LD_1LE0LG_0LC0LE_1LA0RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_0LF0RD_1RE0RG_0RC0RE_1RA0LE_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5000_11 : ~halts (TM_from_str "1RB0RB_1LC0RA_0RF0LD_1LE0LG_0LC0LE_1LA0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_0LF0RD_1RE0RG_0RC0RE_1RA0LF_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5000_12 : ~halts (TM_from_str "1RB0RB_1LC0RA_0RF0LD_1LE0RB_0LC0LG_1LA0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_0LF0RD_1RE0LB_0RC0RG_1RA0LF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5000_13 : ~halts (TM_from_str "1RB0RB_1LC0RA_0RF0LD_1LE0RC_0LC0LG_1LA0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_0LF0RD_1RE0LC_0RC0RG_1RA0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5000_14 : ~halts (TM_from_str "1RB0RB_1LC0RA_0RF0LD_1LE0RC_0LC0LG_1LA0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_0LF0RD_1RE0LC_0RC0RG_1RA0LF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
