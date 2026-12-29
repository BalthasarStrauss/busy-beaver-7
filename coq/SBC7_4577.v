(* SBC7_4577.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4577) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_4577_00 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LD0RA_0LC0LE_1RA0LF_0LB1RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4577_01 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LD1LE_0LE0LC_0LA0RF_---1RB_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LG_1RD1RE_0RE0RC_0RA0LF_---1LB_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4577_02 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LD1LE_0LE0LC_0LA0RF_---1RB_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LG_1RD1RE_0RE0RC_0RA0LF_---1LB_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4577_03 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LD1LE_0LE0LC_0LA0RF_---1RB_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LG_1RD1RE_0RE0RC_0RA0LF_---1LB_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_4577_04 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LD1LE_0RF0LC_0RD0RA_0LA1LG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_4577_05 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LD1LE_1RF0LC_0RD0RA_1RC0RA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4577_06 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LD1LF_0LF0LE_---1LF_0LA0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LG_1RD1RF_0RF0RE_---1RF_0RA0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4577_07 : ~halts (TM_from_str "1RB0RA_0LB0RC_0RD1RE_1LE1RF_0LF---_1RG0LC_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_4577_08 : ~halts (TM_from_str "1RB0RA_0LB1LC_0RD0LA_1LE1RC_0LF0LG_1RC1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RB1RC_0LD0RA_1RE1LC_0RF0RG_1LC1RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_4577_09 : ~halts (TM_from_str "1RB0RA_0LB1LC_1LD0LF_0LE0RF_1LA---_1RG0LD_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RB1RC_1RD0RF_0RE0LF_1RA---_1LG0RD_0LD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_4577_10 : ~halts (TM_from_str "1RB0RA_0LB1LC_1LD0LF_0LE0RF_1LA---_1RG0LD_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RB1RC_1RD0RF_0RE0LF_1RA---_1LG0RD_0LD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_4577_11 : ~halts (TM_from_str "1RB0RA_0LB1LC_1LD0LF_0LE0RF_1LA---_1RG0LD_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RB1RC_1RD0RF_0RE0LF_1RA---_1LG0RD_0LD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_4577_12 : ~halts (TM_from_str "1RB0RA_0LB1LC_1LD0LF_0LE0RF_1LA---_1RG0LD_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RB1RC_1RD0RF_0RE0LF_1RA---_1LG0RD_0LD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4577_13 : ~halts (TM_from_str "1RB0RA_0LB1RC_1LD0RD_1RA1LE_0LF0LG_1LD1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_4577_14 : ~halts (TM_from_str "1RB0RA_0LB1RC_1LD0RD_1RA1LE_0LF1LG_1LD1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.
