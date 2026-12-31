(* SBC7_19348.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19348) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19348_00 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LB0RF_0LC1LE_0RB0LA_1RG---_0LE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19348_01 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LB0RF_0LC1LE_0RB0LA_1RG---_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19348_02 : ~halts (TM_from_str "1RB1LA_1RC1RE_0LD1LD_1RA0LC_---0RF_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19348_03 : ~halts (TM_from_str "1RB1LA_1RC1RE_0LD1LD_1RA0LC_---0RF_1RD1RG_1RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19348_04 : ~halts (TM_from_str "1RB1LA_1RC1RE_0LD1LD_1RA0LC_---1LF_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19348_05 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RF_0RB0LA_0LC1LD_1RG---_0LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E D [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19348_06 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RF_0RB0LA_0LC1LD_1RG---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E D [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19348_07 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1LD_1RA0LC_---0RF_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19348_08 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1LD_1RA0LC_---1LF_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10111 d1=11111 d1a=11 *)
Lemma sbc7_19348_09 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD0LG_1LA0RB_1RD0RF_---0RG_1LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [1;1;1;1] [0] [1;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19348_10 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_0LB1LE_1RA0LC_0RG0RB_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19348_11 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0RB_1RE0LE_1LD1RF_1RA0RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [1] [1;1;1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19348_12 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0RB_1RE0LE_1LD1RF_1RA1RG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [1] [1;1;1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19348_13 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD0LG_1LA1LE_0LD0LC_0RB0LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19348_14 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD0LG_1LA1LE_0LD0LC_0RB0RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
