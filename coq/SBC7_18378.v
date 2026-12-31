(* SBC7_18378.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18378) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18378_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LG_1RE1RG_0RG0RF_0RB---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18378_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LG_1RE0LB_1RB0RF_0RB---_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18378_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LG_1RE0LB_1RB0RF_0RB---_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18378_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LG_1RE0LB_1RB0RF_0RB---_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18378_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LG_1RE0LB_1RB0RF_0RB---_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18378_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LG_1RE0LB_1RB0RF_0RG---_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18378_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LG_1RE0LB_1RB0RF_1RC---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18378_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LG_1RE0LB_1RB0RF_1RC---_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18378_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LG_1RE0LB_1RB1RF_0RB---_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18378_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LG_1RE0LC_1RB0RF_0RB---_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18378_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LG_1RE0LC_1RB0RF_0RB---_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18378_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LG_1RE0LC_1RB0RF_0RB---_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18378_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LG_1RE0LC_1RB0RF_0RG---_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18378_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LG_1RE0LC_1RB0RF_0RG---_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18378_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LG_1RE0LC_1RB0RF_1RC---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
