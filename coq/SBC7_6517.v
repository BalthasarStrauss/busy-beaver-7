(* SBC7_6517.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6517) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6517_00 : ~halts (TM_from_str "1RB0RG_0LC0RD_0LF0RD_1RE1LB_1LF0RA_1LD0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LD_0RF0LD_1LE1RB_1RF0LA_1RD0RC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6517_01 : ~halts (TM_from_str "1RB0RG_0LC0RD_0LF1RD_1LE0LB_1RA1LF_0RD1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_6517_02 : ~halts (TM_from_str "1RB0RG_0LC0RD_0RC1RD_0RE0LA_1LF1RA_0LA1LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_6517_03 : ~halts (TM_from_str "1RB0RG_0LC0RD_0RC1RD_0RE0LD_1LF1RA_0LA1LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6517_04 : ~halts (TM_from_str "1RB0RG_0LC0RD_0RF1RD_1LE0LD_1RA0LB_0LD---_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6517_05 : ~halts (TM_from_str "1RB0RG_0LC0RD_0RF1RD_1LE0RF_1RA0LB_0LD---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6517_06 : ~halts (TM_from_str "1RB0RG_0LC0RD_0RF1RD_1LE0RF_1RA1LC_0LD0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_6517_07 : ~halts (TM_from_str "1RB0RG_0LC0RD_1LA0LD_1RE0RE_1LB1RF_0RB1RA_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6517_08 : ~halts (TM_from_str "1RB0RG_0LC0RD_1LA1LC_1LE1RE_0RF0RB_1RA1RD_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_6517_09 : ~halts (TM_from_str "1RB0RG_0LC0RD_1LD1LC_1RE0LB_1LC0RF_0RD1RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LD_1RD1RC_1LE0RB_1RC0LF_0LD1LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_6517_10 : ~halts (TM_from_str "1RB0RG_0LC0RD_1LD1LC_1RE0LB_1LC0RF_0RD1RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LD_1RD1RC_1LE0RB_1RC0LF_0LD1LA_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_6517_11 : ~halts (TM_from_str "1RB0RG_0LC0RD_1LD1LC_1RE0LB_1LC0RF_0RG1RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LD_1RD1RC_1LE0RB_1RC0LF_0LG1LA_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6517_12 : ~halts (TM_from_str "1RB0RG_0LC0RD_1LD1RC_1RE0LB_0RF0RF_0RA0LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_6517_13 : ~halts (TM_from_str "1RB0RG_0LC0RD_1LD1RC_1RE0LB_0RF0RF_0RA0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6517_14 : ~halts (TM_from_str "1RB0RG_0LC0RD_1LD1RC_1RE0LB_0RF0RF_0RA1LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
