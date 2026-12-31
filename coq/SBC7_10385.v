(* SBC7_10385.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10385) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10385_00 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LC_0LD0RA_1RA1RD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10385_01 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LC_0LD0RA_1RA1RE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10385_02 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LC_0RC0RA_1RA1LE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10385_03 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LC_0RD0RA_1RA1LE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10385_04 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LC_0RE0RA_1RA0LB_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10385_05 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LC_0RE0RA_1RA0LC_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10385_06 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LC_1LC0RA_1RA0LE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10385_07 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LC_1LC0RA_1RA1RD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10385_08 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LC_1LD0RA_1RA0LE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10385_09 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LC_1LD0RA_1RA1RD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10385_10 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LC_1RB0RA_1RA1RE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10385_11 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE1RA_0LD0RA_0RE0LB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10385_12 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE1RA_0LD0RA_0RE0LC_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10385_13 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE1RA_0LD0RA_0RE1RE_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10385_14 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LD_1LE1LA_1LF0LA_0RB1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD0RD_1RE1RA_1RF0RA_0LB1RA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 3%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 20000%N. Qed.
