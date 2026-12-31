(* SBC7_10613.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10613) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10613_00 : ~halts (TM_from_str "1RB1RB_0LC0RA_1LF0RD_0RE---_1LD1RC_1LG0LB_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10613_01 : ~halts (TM_from_str "1RB1RB_0LC0RA_1LF0RD_0RE---_1LD1RC_1RG0LB_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10613_02 : ~halts (TM_from_str "1RB1RB_0LC0RA_1LF0RD_0RE---_1RC0LB_1LG0LB_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10613_03 : ~halts (TM_from_str "1RB1RB_0LC0RA_1LF0RD_0RE---_1RC0LB_1LG1LD_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10613_04 : ~halts (TM_from_str "1RB1RB_0LC0RA_1LF0RD_0RE---_1RC0LB_1RG0LB_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10613_05 : ~halts (TM_from_str "1RB1RB_0LC0RA_1LF0RD_0RE---_1RC0LB_1RG1LD_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10613_06 : ~halts (TM_from_str "1RB1RB_0LC0RA_1LF0RD_0RE---_1RC0LD_1LG0LB_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10613_07 : ~halts (TM_from_str "1RB1RB_0LC0RA_1LF0RD_0RE---_1RC0LD_1RG0LB_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10613_08 : ~halts (TM_from_str "1RB1RB_0LC0RA_1LF0RD_0RE---_1RC1RC_1LG0LB_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10613_09 : ~halts (TM_from_str "1RB1RB_0LC0RA_1LF0RD_0RE---_1RC1RC_1RG0LB_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10613_10 : ~halts (TM_from_str "1RB1RB_0LC0RB_1RE1LD_0LE0LE_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0LB_1LE1RD_0RE0RE_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10613_11 : ~halts (TM_from_str "1RB1RB_0LC0RB_1RE1LD_0LE0RC_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0LB_1LE1RD_0RE0LC_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10613_12 : ~halts (TM_from_str "1RB1RB_0LC0RB_1RE1LD_0LE1LB_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0LB_1LE1RD_0RE1RB_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10613_13 : ~halts (TM_from_str "1RB1RB_0LC0RC_0RD0RC_1RE0LE_0LF0RG_1LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10613_14 : ~halts (TM_from_str "1RB1RB_0LC0RC_0RD1LA_1RE0LE_0LF0RG_1LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
