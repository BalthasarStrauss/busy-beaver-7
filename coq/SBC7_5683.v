(* SBC7_5683.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5683) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5683_00 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD0RB_0LA0LE_1LF1LC_0RE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LB_1RD0LB_0RA0RE_1RF1RC_0LE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5683_01 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RF_1RB1LE_0LC1LF_0RA0LG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5683_02 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RF_1RB1LE_0LC1LF_0RA0LG_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5683_03 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RF_1RB1LE_0LC1LF_0RA0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5683_04 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RF_1RB1LE_0LC1LF_0RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5683_05 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RF_1RB1LE_0LC1LF_0RA1LG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5683_06 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RF_1RB1LE_0LC1LF_0RA1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5683_07 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RG_0RF1LE_0LC0LC_---1LA_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5683_08 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RG_0RF1LE_0LC0LC_---1LA_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_5683_09 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RG_0RF1LE_0LC0RD_---1LA_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5683_10 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RG_0RF1LE_0LC0RD_---1LA_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5683_11 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RG_0RF1LE_0LC1RF_---1LA_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5683_12 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RG_0RF1LE_0LC1RF_---1LA_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5683_13 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RG_0RF1LE_1RD0LC_---1LA_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5683_14 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RG_0RF1LE_1RD0LC_---1LA_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.
