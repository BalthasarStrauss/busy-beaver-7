(* SBC7_4231.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4231) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4231_00 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0RB_1LE0RA_0LA0RC_1LE1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_4231_01 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0RB_1LE1RA_0LA0RC_1LE0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_4231_02 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0RB_1LE1RA_0LA0RE_1LE0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100111 d1=100110 d1a=1 *)
Lemma sbc7_4231_03 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0RG_1RE0RA_1LA0LB_0RD0LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;1] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4231_04 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD1LF_1RE0RG_1LC---_1LB1LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RG_0LD1RF_1LE0LG_1RC---_1RB1RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100111 d1=100110 d1a=1 *)
Lemma sbc7_4231_05 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD1RB_1RE0RA_1LA0LB_0RD0LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;1] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4231_06 : ~halts (TM_from_str "1RB0LF_1RC1LG_1LD0RA_1RG0LE_1LD1LF_0RD---_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4231_07 : ~halts (TM_from_str "1RB0LF_1RC1LG_1LD0RB_1RC0LE_1LA0RB_0LD---_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RG_1RD0LB_1LC0RE_1RA0LB_0RD---_0LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4231_08 : ~halts (TM_from_str "1RB0LF_1RC1LG_1LD0RB_1RC0LE_1LA0RB_0LD---_0RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RG_1RD0LB_1LC0RE_1RA0LB_0RD---_0LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4231_09 : ~halts (TM_from_str "1RB0LF_1RC1LG_1LD0RB_1RC0LE_1LA0RD_0LD---_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RG_1RD0LB_1LC0RE_1RA0LD_0RD---_0LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4231_10 : ~halts (TM_from_str "1RB0LF_1RC1LG_1LD0RB_1RC0LE_1LA0RD_0LD---_0RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RG_1RD0LB_1LC0RE_1RA0LD_0RD---_0LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4231_11 : ~halts (TM_from_str "1RB0LF_1RC1LG_1LD1LG_0LG0LE_---1RF_0LC1RB_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RG_1RD1RG_0RG0RE_---1LF_0RC1LB_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4231_12 : ~halts (TM_from_str "1RB0LF_1RC1LG_1RD1LE_0LE0LG_---0RF_1LG0RC_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4231_13 : ~halts (TM_from_str "1RB0LF_1RC1LG_1RD1LE_0RE0LB_1LF0RF_0LC1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RG_1LD1RE_0LE0RB_1RF0LF_0RC1LD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4231_14 : ~halts (TM_from_str "1RB0LF_1RC1RA_0LD1LA_0RF0RE_1LC---_1LG0RA_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_0RD1RA_0LF0LE_1RC---_1RG0LA_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.
