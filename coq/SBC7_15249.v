(* SBC7_15249.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15249) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15249_00 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0LB_0LC1LF_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15249_01 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0LC_1RF0RF_1RD1RG_0LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15249_02 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0LC_1RF0RF_1RD1RG_0LB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15249_03 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0LC_1RF1LF_1RD1RG_0LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15249_04 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0RG_1RF0RF_1RD1RG_0LB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15249_05 : ~halts (TM_from_str "1RB1LA_0LC1RE_1LD0RB_1RA0LC_---0RF_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15249_06 : ~halts (TM_from_str "1RB1LA_0LC1RE_1LD0RB_1RA0LC_---0RF_1RD1RG_1RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15249_07 : ~halts (TM_from_str "1RB1LA_0LC1RE_1LD0RB_1RA0LC_---1LF_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15249_08 : ~halts (TM_from_str "1RB1LA_0LC1RE_1LD0RB_1RA0LG_1RF0RF_1RD1RE_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15249_09 : ~halts (TM_from_str "1RB1LA_0LC1RE_1RE1LD_1RA0LA_---0RF_0RD0RG_1RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15249_10 : ~halts (TM_from_str "1RB1LA_0LC1RE_1RF0LD_0RE1LA_0RB0LC_1RG---_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_15249_11 : ~halts (TM_from_str "1RB1LA_0LC1RF_1LC1RD_0RB1RE_0LB1LG_0RC0LE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [0] [1;0] [0] [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_15249_12 : ~halts (TM_from_str "1RB1LA_0LC1RG_1LC1RD_0RB1RE_0RC1LF_---0LA_0LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [0] [1;0] [0] [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_15249_13 : ~halts (TM_from_str "1RB1LA_0LC1RG_1LC1RD_0RB1RE_0RC1LF_---0LA_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [0] [1;0] [0] [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15249_14 : ~halts (TM_from_str "1RB1LA_0LC1RG_1RE0RD_1RC0RE_1RF0LA_0LE---_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
