(* SBC7_5530.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5530) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5530_00 : ~halts (TM_from_str "1RB0RD_0LC1LE_1RD1LB_0RE0LC_0LA1RF_0RA0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5530_01 : ~halts (TM_from_str "1RB0RD_0LC1LE_1RD1LB_0RE0LC_0LA1RF_0RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5530_02 : ~halts (TM_from_str "1RB0RD_0LC1LE_1RD1LB_0RE0RA_0LA0RF_1LC0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5530_03 : ~halts (TM_from_str "1RB0RD_0LC1LE_1RD1LB_0RE0RG_0LA1RF_0RA0LC_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5530_04 : ~halts (TM_from_str "1RB0RD_0LC1LE_1RD1LB_0RE0RG_0LA1RF_0RA0LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5530_05 : ~halts (TM_from_str "1RB0RD_0LC1LE_1RD1LB_0RE0RG_0LA1RF_0RA0RD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5530_06 : ~halts (TM_from_str "1RB0RD_0LC1LE_1RD1LB_0RE0RG_0LA1RF_0RA0RD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5530_07 : ~halts (TM_from_str "1RB0RD_0LC1LE_1RD1LB_0RE0RG_0LA1RF_0RA0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5530_08 : ~halts (TM_from_str "1RB0RD_0LC1LE_1RG1RD_1LE---_0RG1RF_1LB0LF_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=010110 d1a=- *)
Lemma sbc7_5530_09 : ~halts (TM_from_str "1RB0RD_0LC1LF_0LD1LB_1RE0LA_0RA1RB_0LG0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RF_0RD1RB_1LE0RA_0LA1LB_0RG0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5530_10 : ~halts (TM_from_str "1RB0RD_0LC1LF_0RD1LB_1RE0LC_1LC1RC_0LD1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RF_0LD1RB_1LE0RC_1RC1LC_0RD1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_5530_11 : ~halts (TM_from_str "1RB0RD_0LC1LF_0RE0RD_1LB1RA_1LF---_1LG1LC_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RF_0LE0LD_1RB1LA_1RF---_1RG1RC_1LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_5530_12 : ~halts (TM_from_str "1RB0RD_0LC1LF_0RE0RD_1LB1RA_1LF---_1LG1LC_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RF_0LE0LD_1RB1LA_1RF---_1RG1RC_1LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5530_13 : ~halts (TM_from_str "1RB0RD_0LC1LF_1LD1LC_1RE0LB_1RG0RF_0RA1RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RF_1RD1RC_1LE0RB_1LG0LF_0LA1LE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_5530_14 : ~halts (TM_from_str "1RB0RD_0LC1LF_1LF0RD_0RE---_1LA1RA_1LG0LF_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RF_1RF0LD_0LE---_1RA1LA_1RG0RF_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;0;1] [1;0;1] 15000%N. Qed.
