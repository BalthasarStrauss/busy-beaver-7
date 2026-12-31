(* SBC7_13792.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13792) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_13792_00 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RF_0LE1LA_1RG1RB_0RE0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_13792_01 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RF_1LC0RE_0LC---_0RB1RG_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13792_02 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB---_0LA1RE_1LA0RF_1LG0RD_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13792_03 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB---_0LA1RE_1LA1RF_0RA0LG_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13792_04 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB0RA_0LA1RE_1LA0RF_1LB0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13792_05 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB0RF_0LA1RE_1LA0RC_1RG1RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13792_06 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB0RG_0LA1RE_1LA1RF_0RA0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13792_07 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB0RG_0LA1RE_1LA1RF_0RA1LC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_13792_08 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB1RE_1LE1LA_1LA1RF_---1RG_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13792_09 : ~halts (TM_from_str "1RB0LD_1RC1RD_1RD---_0LA1RE_1LA1RF_0RA0RG_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13792_10 : ~halts (TM_from_str "1RB0LD_1RC1RD_1RD---_0LA1RE_1LA1RF_0RA0RG_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13792_11 : ~halts (TM_from_str "1RB0LD_1RC1RD_1RD---_0LA1RE_1LA1RF_0RA0RG_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_13792_12 : ~halts (TM_from_str "1RB0LD_1RC1RD_1RD0RB_0LA1RE_1LA1RF_0RG0RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E C [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13792_13 : ~halts (TM_from_str "1RB0LD_1RC1RD_1RD0RB_0LA1RE_1LA1RF_0RG0RC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13792_14 : ~halts (TM_from_str "1RB0LD_1RC1RD_1RD1RD_0LA1RE_1LA1RF_0RA0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.
