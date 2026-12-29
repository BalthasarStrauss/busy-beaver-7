(* SBC7_5638.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5638) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5638_00 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RD0LC_0LE0RF_1LA1LC_1RB---_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5638_01 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RD0LC_0LE0RF_1RA1LC_1RB---_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_5638_02 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RD0LD_0LE0RF_0RC0LB_0RA---_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_5638_03 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RD0LD_0LE0RF_0RC0LB_0RA---_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_5638_04 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RD0LD_0LE0RF_0RC0LB_0RA---_1RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5638_05 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RD1LB_0LA0RE_1LF1RF_1RE0RA_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5638_06 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RE1LD_0LC0RE_0RF1LA_1LD1RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_5638_07 : ~halts (TM_from_str "1RB0RD_1LC1LA_0LE1RA_0RB1RB_0LF0LG_1RB1LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_0RE1LA_0LB1LB_0RF0RG_1LB1RB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5638_08 : ~halts (TM_from_str "1RB0RD_1LC1LA_0LE1RA_1LE1RB_0LF0RG_1RB1LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_0RE1LA_1RE1LB_0RF0LG_1LB1RD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5638_09 : ~halts (TM_from_str "1RB0RD_1LC1LA_0RA0LD_1LE0LE_1RC1LF_0LC1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_0LA0RD_1RE0RE_1LC1RF_0RC1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5638_10 : ~halts (TM_from_str "1RB0RD_1LC1LA_1LE0LD_0LC1LG_1RF0LF_1RB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_1RE0RD_0RC1RG_1LF0RF_1LB0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5638_11 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RA0LB_1RE0LB_1RG0RF_0RG---_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5638_12 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RA0LB_1RE0LF_0RF0RE_0LG0RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5638_13 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RA0LB_1RE0LF_0RF0RE_1LG0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5638_14 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RA0LB_1RE0LG_0RG0RF_0RG---_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
