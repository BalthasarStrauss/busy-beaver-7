(* SBC7_3392.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3392) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=111111 d1a=11111 *)
Lemma sbc7_3392_00 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0RA_1RE---_1RF1RA_1LF0LG_1LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_3392_01 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1LA_1LA---_0LF1LD_1LB0RB_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3392_02 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1LD_1RE0LF_1LD0RA_1LD1RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3392_03 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1RC_1LA0RA_1LF0RA_0LA0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_0RD1LC_1RA0LA_1RF0LA_0RA0RF_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3392_04 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1RC_1LA0RA_1LF1LB_0LA0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_0RD1LC_1RA0LA_1RF1RB_0RA0RF_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3392_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1RC_1LA0RA_1LF1RC_0LA0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_0RD1LC_1RA0LA_1RF1LC_0RA0RF_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_3392_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD0LA_1LC1RE_0LF0RA_1LA1RF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_3392_07 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD0LA_1LC1RE_0LF0RA_1LA1RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3392_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD0LA_1RE0LC_0LF0RA_1LA1RF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3392_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD0LA_1RE0LC_0LF0RA_1LA1RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3392_10 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD0LA_1RE0LE_0LF0RA_1LA1RF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3392_11 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD0LA_1RE0LE_0LF0RA_1LA1RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3392_12 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD0LA_1RE0LG_0LF0RA_1LA1RF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3392_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD0LA_1RE0LG_0LF0RA_1LA1RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_3392_14 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD0LA_1RE1RE_0LF0RA_1LA1RF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.
