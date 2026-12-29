(* SBC7_2995.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2995) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2995_00 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RB_1LE1LB_1LB0LF_0LA1RC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LB_1RE1RB_1RB0RF_0RA1LC_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2995_01 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RB_1LE1LB_1LF0LF_0LA1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LB_1RE1RB_1RF0RF_0RA1LC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2995_02 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RB_1LE1LB_1LF0LF_0LA1RC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LB_1RE1RB_1RF0RF_0RA1LC_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2995_03 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RB_1LE1LB_1LG0LF_0LA1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LB_1RE1RB_1RG0RF_0RA1LC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2995_04 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RB_1LE1LB_1LG0LF_0LA1RC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LB_1RE1RB_1RG0RF_0RA1LC_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2995_05 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RB_1LE1LB_1RC0LF_0LA1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LB_1RE1RB_1LC0RF_0RA1LC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2995_06 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RB_1LE1LB_1RC0LF_0LA1RC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LB_1RE1RB_1LC0RF_0RA1LC_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2995_07 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RB_1LE1LB_1RD0LF_0LA1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LB_1RE1RB_1LD0RF_0RA1LC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2995_08 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RB_1LE1LB_1RD0LF_0LA1RC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LB_1RE1RB_1LD0RF_0RA1LC_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=110110 d1a=11 *)
Lemma sbc7_2995_09 : ~halts (TM_from_str "1RB0LD_1RC1LG_1RD---_0RE0LE_1RF0RB_0LB0LA_0LF0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_2995_10 : ~halts (TM_from_str "1RB0LD_1RC1LG_1RD0RC_1LE1RF_1RC1LA_0RA0RB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_2995_11 : ~halts (TM_from_str "1RB0LD_1RC1RA_0RD0RF_1LC0LE_1LA0RD_1RG0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_2995_12 : ~halts (TM_from_str "1RB0LD_1RC1RA_0RD0RF_1LC0LE_1LA0RD_1RG1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_2995_13 : ~halts (TM_from_str "1RB0LD_1RC1RA_0RD0RF_1LC0LE_1LA1LA_1RG0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_2995_14 : ~halts (TM_from_str "1RB0LD_1RC1RA_0RD0RF_1LC0LE_1LA1LA_1RG1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.
