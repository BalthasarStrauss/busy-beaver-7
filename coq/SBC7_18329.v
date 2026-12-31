(* SBC7_18329.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18329) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18329_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA0LD_1LC---_0RA0RF_1RE0RG_0RG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18329_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA0LD_1LC0RE_0RA0RF_1RE0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18329_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LD0LB_1RB0LB_0RA0RF_1RE0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18329_03 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LD0LB_1RB1LE_0RA0RF_1RE0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_18329_04 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RF0LD_1LA1LF_1RA1LF_0RA0LG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18329_05 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RD0LB_0RB1LE_---1LA_0RA0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18329_06 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE0LD_0RE0RB_0LB0RA_0RE0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18329_07 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE1LD_0RA0LB_1RG0RA_0RE1LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18329_08 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE1LD_0RA0LB_1RG0RA_0RE1LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18329_09 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE1LD_0RA0LB_1RG0RA_0RE1LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18329_10 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE1LD_0RA1RE_1LD0RA_0RE0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18329_11 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE1LD_0RD0LB_1RG0RA_0RE1LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18329_12 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE1LD_0RD0LB_1RG0RA_0RE1LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18329_13 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE1LD_0RD0LB_1RG0RA_0RE1LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18329_14 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LA0LD_1RE---_0RF1RC_1LA0LD_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [0] [0] [1;0] [0] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
