(* SBC7_20287.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20287) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20287_00 : ~halts (TM_from_str "1RB1RF_0LC1LD_0LB1RC_1LE0LB_1RA0RB_0RG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20287_01 : ~halts (TM_from_str "1RB1RF_0LC1LD_0LC1LD_1LE0LC_1RA0RB_0RG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20287_02 : ~halts (TM_from_str "1RB1RF_0LC1LD_0LC1LD_1LE0LG_1RA0RB_0RE0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20287_03 : ~halts (TM_from_str "1RB1RF_0LC1LD_0LE1LD_1LE0LG_1RA0RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20287_04 : ~halts (TM_from_str "1RB1RF_0LC1LD_0LE1LD_1LE0LG_1RA0RC_1RE0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20287_05 : ~halts (TM_from_str "1RB1RF_0LC1LD_0LF1LD_1LE0LG_1RA0RB_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20287_06 : ~halts (TM_from_str "1RB1RF_0LC1LD_0LF1LD_1LE0LG_1RA0RB_0RE0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20287_07 : ~halts (TM_from_str "1RB1RF_0LC1LD_1LG1LD_1LE0LG_1RA0RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20287_08 : ~halts (TM_from_str "1RB1RF_0LC1LD_1RA1LD_1LE0LG_1RA0RB_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20287_09 : ~halts (TM_from_str "1RB1RF_0LC1LD_1RA1LD_1LE0LG_1RA0RB_0RE0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20287_10 : ~halts (TM_from_str "1RB1RF_0LC1LD_1RA1LD_1LE0LG_1RA0RB_1RE0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20287_11 : ~halts (TM_from_str "1RB1RF_0LC1LD_1RA1LD_1LE0LG_1RA0RB_1RE0RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20287_12 : ~halts (TM_from_str "1RB1RF_0LC1LD_1RD0RB_0LE1RA_1LA1LC_0RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_20287_13 : ~halts (TM_from_str "1RB1RF_0LC1LD_1RD1LB_0RE0RG_1LB1RA_0RG---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_20287_14 : ~halts (TM_from_str "1RB1RF_0LC1LE_0LD1LB_1RA0LA_0RF0RE_1LD0LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RE_0RD1RB_1LA0RA_0LF0LE_1RD0RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F A B [0] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.
