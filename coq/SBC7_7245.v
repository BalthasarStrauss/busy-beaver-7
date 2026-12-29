(* SBC7_7245.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7245) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7245_00 : ~halts (TM_from_str "1RB1LB_0LC1LD_0RF0LD_0LE0RE_1RC1RG_1LD1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RD_0LF0RD_0RE0LE_1LC1LG_1RD1RE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7245_01 : ~halts (TM_from_str "1RB1LB_0LC1LD_0RF0LD_0LE0RE_1RC1RG_1LD1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RD_0LF0RD_0RE0LE_1LC1LG_1RD1LC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_7245_02 : ~halts (TM_from_str "1RB1LB_0LC1LD_1LF0RD_0RE---_0RC1RG_0LA0RF_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7245_03 : ~halts (TM_from_str "1RB1LB_0LC1LD_1RD1LA_0RF0LE_0RF0LG_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RD_1LD1RA_0LF0RE_0LF0RG_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7245_04 : ~halts (TM_from_str "1RB1LB_0LC1LD_1RD1LB_0RE---_1LB1RF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7245_05 : ~halts (TM_from_str "1RB1LB_0LC1LD_1RD1LB_0RE---_1LG1RF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7245_06 : ~halts (TM_from_str "1RB1LB_0LC1LD_1RD1LB_0RE---_1RA1RF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7245_07 : ~halts (TM_from_str "1RB1LB_0LC1LD_1RD1LB_0RE---_1RA1RF_0RG0LC_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7245_08 : ~halts (TM_from_str "1RB1LB_0LC1LD_1RE1LA_0LG0LE_0RF0LB_1LB0RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RD_1LE1RA_0RG0RE_0LF0RB_1RB0LB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7245_09 : ~halts (TM_from_str "1RB1LB_0LC1LD_1RE1LA_0RF0LE_0RF0LG_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RD_1LE1RA_0LF0RE_0LF0RG_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7245_10 : ~halts (TM_from_str "1RB1LB_0LC1LE_1RA1LD_0RA1RF_---0RD_1RG0RG_1LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7245_11 : ~halts (TM_from_str "1RB1LB_0LC1LE_1RE1LD_0LE1RA_0RF0LG_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RE_1LE1RD_0RE1LA_0LF0RG_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7245_12 : ~halts (TM_from_str "1RB1LB_0LC1LF_0RD1LB_1RE0LC_1LA1RC_0LD0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RF_0LD1RB_1LE0RC_1RA1LC_0RD0RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7245_13 : ~halts (TM_from_str "1RB1LB_0LC1LF_1LD1RD_0RE0LE_0RC1LA_---0LG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RF_1RD1LD_0LE0RE_0LC1RA_---0RG_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7245_14 : ~halts (TM_from_str "1RB1LB_0LC1LF_1LE0RD_1RE---_0LA1RF_0RG0RC_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
