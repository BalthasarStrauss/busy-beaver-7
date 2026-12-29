(* SBC7_3832.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3832) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3832_00 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RD0LD_0RE1LB_1LB1RC_0RG0RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3832_01 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RD0RB_1RE0LE_1LA0RC_---1LG_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3832_02 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RD1LB_0RE---_1LB1RF_0RG0LB_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3832_03 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RD1LB_0RE---_1LB1RF_0RG1LB_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3832_04 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RD1LB_0RE---_1LG1RF_0RG1LB_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3832_05 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RD1LB_0RE---_1LG1RF_0RG1RG_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3832_06 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RD1LB_0RE---_1RA1RF_0RG1LG_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3832_07 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RD1LB_0RE---_1RB1RF_0RG0LB_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3832_08 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RD1LB_0RE0LG_1LB1RC_0RD0LD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3832_09 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RD1LB_0RE0LG_1LB1RC_0RD1RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3832_10 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RD1LB_0RE0RD_1RA0RF_1LC1LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3832_11 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RD1LB_0RE1LF_1LB1RC_---0RG_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3832_12 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RD1LB_0RE1LF_1LB1RC_---0RG_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3832_13 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RE1LD_1LB1RE_0RD1LA_0RE0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LA_1LE1RD_1RB1LE_0LD1RA_0LE0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3832_14 : ~halts (TM_from_str "1RB0LF_0LC1RB_---0RD_1RE1LF_1LD1LB_1LA1LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LB_---0LD_1LE1RF_1RD1RB_1RA1RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.
