(* SBC7_18467.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18467) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18467_00 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RA0LD_1LA1RC_1RF---_1RC0RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18467_01 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RA0LD_1LA1RC_1RF---_1RC0RG_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18467_02 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RA0LD_1LA1RC_1RF---_1RC0RG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18467_03 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RA0LD_1LA1RC_1RF---_1RC0RG_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18467_04 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RA0LD_1LA1RC_1RF---_1RC0RG_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18467_05 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RB0LD_1LA1RG_1RF1RG_1RB0RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18467_06 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RB0LD_1LA1RG_1RF1RG_1RB0RC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18467_07 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA0LD_1LC---_0RA0RF_1RE0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18467_08 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA0LD_1LC---_0RA0RF_1RE0RG_0RG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18467_09 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA0LD_1LC0LG_0RA0RF_1RE1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18467_10 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA0LD_1LC0LG_0RA0RF_1RE1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18467_11 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA0LD_1LC0RA_0RA0RF_1RE1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18467_12 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA0LD_1LC0RE_0RA0RF_1RE0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18467_13 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA0LD_1LC0RG_0RA0RF_1RE1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18467_14 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA0LD_1LC1LB_0RA0RF_1RE1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
