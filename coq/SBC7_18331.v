(* SBC7_18331.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18331) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18331_00 : ~halts (TM_from_str "1RB0LB_1LC1RB_1RD0LB_1RE1RD_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18331_01 : ~halts (TM_from_str "1RB0LB_1LC1RB_1RD0LB_1RE1RD_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18331_02 : ~halts (TM_from_str "1RB0LB_1LC1RB_1RD0LB_1RG1RE_0RF0LG_---1LD_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18331_03 : ~halts (TM_from_str "1RB0LB_1LC1RB_1RD0LB_1RG1RE_1RF0LF_---0RD_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18331_04 : ~halts (TM_from_str "1RB0LB_1LC1RB_1RD0LB_1RG1RE_1RF0LG_---0RD_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_18331_05 : ~halts (TM_from_str "1RB0LB_1LC1RC_0RE0RD_0RB0LD_1RF0LF_1LA1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E D [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_18331_06 : ~halts (TM_from_str "1RB0LB_1LC1RC_0RF0LD_1LE0RG_1RE0RA_0RD0LA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_18331_07 : ~halts (TM_from_str "1RB0LB_1LC1RC_0RF0RD_0RB0LE_1LA1RG_1RE1LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F D [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_18331_08 : ~halts (TM_from_str "1RB0LB_1LC1RC_0RG0LD_0LE0RF_1RF1LC_0RA---_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B D [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18331_09 : ~halts (TM_from_str "1RB0LB_1LC1RD_0LD0RA_1RE0LE_0RB0LF_0RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18331_10 : ~halts (TM_from_str "1RB0LB_1LC1RD_0LD0RA_1RE1LC_0RB0LF_---0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18331_11 : ~halts (TM_from_str "1RB0LB_1LC1RD_0LD0RA_1RE1LC_0RB0LF_0RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18331_12 : ~halts (TM_from_str "1RB0LB_1LC1RD_0LD0RA_1RE1LC_0RB0LF_0RG0RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18331_13 : ~halts (TM_from_str "1RB0LB_1LC1RD_0LD0RA_1RE1LC_0RB0RF_0LF0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C D F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18331_14 : ~halts (TM_from_str "1RB0LB_1LC1RD_0LD0RA_1RE1LC_0RB1LF_---0RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
