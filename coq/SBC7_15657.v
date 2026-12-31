(* SBC7_15657.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15657) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15657_00 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD0RG_0RE1RD_0LF---_1LA1LB_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [0] [1;0] [0] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15657_01 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD0RG_1RE1LD_1RB0RA_1RA0LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15657_02 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD1LG_1RE1LD_1RB0RA_0RC0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15657_03 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD1RE_1RA1LD_0LG0RA_0RE0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15657_04 : ~halts (TM_from_str "1RB1LC_1RC0RF_0RD0LD_1RE1LD_0LC1RA_1RB0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15657_05 : ~halts (TM_from_str "1RB1LC_1RC0RF_0RD0LD_1RE1LD_0LC1RA_1RB1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15657_06 : ~halts (TM_from_str "1RB1LC_1RC0RF_0RD0RC_1LE1RG_0LB0RF_0LD0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15657_07 : ~halts (TM_from_str "1RB1LC_1RC0RF_0RD0RC_1LE1RG_0LB0RG_0LD---_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15657_08 : ~halts (TM_from_str "1RB1LC_1RC0RF_0RD0RC_1LE1RG_0LB1RF_0LD0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15657_09 : ~halts (TM_from_str "1RB1LC_1RC0RF_0RD0RC_1LE1RG_0LB1RG_0LD---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15657_10 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD0RB_---0LE_1LF1LF_0LA0LG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD0LB_---0RE_1RF1RF_0RA0RG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15657_11 : ~halts (TM_from_str "1RB1LC_1RC0RF_1RD0LE_0LC1RA_0RA1LE_0LE0RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15657_12 : ~halts (TM_from_str "1RB1LC_1RC0RF_1RD0LE_0LC1RA_0RA1LE_0LE0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15657_13 : ~halts (TM_from_str "1RB1LC_1RC0RF_1RD0LE_0LC1RA_0RA1LE_0LE1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15657_14 : ~halts (TM_from_str "1RB1LC_1RC0RF_1RD0LE_0LC1RA_0RA1LE_1RB0RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
