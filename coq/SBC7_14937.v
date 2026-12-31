(* SBC7_14937.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14937) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14937_00 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_0LB1LF_1RB1LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14937_01 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_0LB1LG_1RB1LD_0RA0RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14937_02 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_0LB1LG_1RB1LD_0RA0RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14937_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_1RC0LB_1RB0RA_0RD0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_14937_04 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_1RC0LB_1RB0RG_0RD0RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F E [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14937_05 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_1RC0LB_1RB0RG_0RD0RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14937_06 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_1RC0LB_1RB1RG_0RD0RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14937_07 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RB0LD_1LE---_1LB1LG_0RC0RB_1LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14937_08 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RB0LD_1LE---_1RF1LG_0RC0RB_1LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14937_09 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RB0LD_1RE0LG_1LA1LE_1RC0RB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14937_10 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RB0LD_1RE1LG_1LA1LE_1RC0RB_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14937_11 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RE0LD_0LC1RB_0RB1RB_0RG0RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14937_12 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RE0LD_0LC1RB_0RB1RB_1RG0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14937_13 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RE0LD_0LC1RB_0RB1RB_1RG0RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14937_14 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RE0LD_0LC1RB_1RA0LF_1RG0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
