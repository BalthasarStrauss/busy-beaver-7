(* SBC7_4966.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4966) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4966_00 : ~halts (TM_from_str "1RB0RB_0RC0LG_0LD0RF_1LE1RA_1RC0LD_1RA0LB_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4966_01 : ~halts (TM_from_str "1RB0RB_0RC0LG_0LD0RG_1LE---_1RC0LF_0RC0RA_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4966_02 : ~halts (TM_from_str "1RB0RB_0RC0LG_0LD0RG_1LE---_1RC0LF_1LE0RA_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4966_03 : ~halts (TM_from_str "1RB0RB_0RC0LG_0LD0RG_1LE---_1RC0LF_1LE1RA_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_4966_04 : ~halts (TM_from_str "1RB0RB_0RC0LG_0LD1LC_1RE1LF_0RF0LA_1LB1RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RG_0RD1RC_1LE1RF_0LF0RA_1RB1LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4966_05 : ~halts (TM_from_str "1RB0RB_0RC0LG_0RD1LF_0LE1RA_0LF1RA_1RC1LE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4966_06 : ~halts (TM_from_str "1RB0RB_0RC0LG_0RD1LF_0LE1RA_0LF1RA_1RC1LE_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_4966_07 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD0RA_1LE---_0LF0LB_1RB1LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RG_1RD0LA_1RE---_0RF0RB_1LB1RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_4966_08 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD0RA_1LE---_0LF1LD_1RB1LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RG_1RD0LA_1RE---_0RF1RD_1LB1RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4966_09 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD0RD_0LE0RB_1RB1LF_1LA---_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RG_1RD0LD_0RE0LB_1LB1RF_1RA---_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4966_10 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD0RD_0LE0RD_1RB1LF_0LB0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RG_1RD0LD_0RE0LD_1LB1RF_0RB0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4966_11 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD0RD_0LE1RB_1RB1LF_0LB0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RG_1RD0LD_0RE1LB_1LB1RF_0RB0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4966_12 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD0RG_0RE---_1RC0LF_1LE0RA_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4966_13 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD0RG_0RE---_1RC0LF_1LE1RA_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4966_14 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD1RE_0LE---_0RF1LF_1LA0RB_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
