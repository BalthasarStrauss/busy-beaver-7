(* SBC7_18878.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18878) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18878_00 : ~halts (TM_from_str "1RB0RB_1RC0RG_0LD---_0RF0LE_0RG1LC_1LA1RF_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18878_01 : ~halts (TM_from_str "1RB0RB_1RC0RG_1LD1RE_1RE0LC_0RF0RB_0RA1LG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D B E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18878_02 : ~halts (TM_from_str "1RB0RB_1RC1LC_0RD0RA_1LC1RE_0LF---_1LG0LF_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18878_03 : ~halts (TM_from_str "1RB0RB_1RC1LC_0RD0RA_1LC1RE_0LF---_1RA0LG_1LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18878_04 : ~halts (TM_from_str "1RB0RB_1RC1LC_0RD0RA_1RE0LD_0LF---_1RA0LG_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18878_05 : ~halts (TM_from_str "1RB0RB_1RC1LC_0RD0RA_1RE0LE_0LF---_1RA0LG_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18878_06 : ~halts (TM_from_str "1RB0RB_1RC1LC_0RD0RA_1RE0LF_0LB---_1LG0LF_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18878_07 : ~halts (TM_from_str "1RB0RB_1RC1LC_0RD0RA_1RE0LG_1RF0RB_0LD---_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18878_08 : ~halts (TM_from_str "1RB0RB_1RC1LC_0RD0RA_1RE1RE_0LF---_1RA0LG_1LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_18878_09 : ~halts (TM_from_str "1RB0RB_1RC1LD_0LD1RG_1RF1LE_1RD0LC_1LB0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18878_10 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD0LA_1LE1RC_0LB0RF_0LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD0RA_1RE1LC_0RB0LF_0RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18878_11 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD1LG_1LE1RF_0LB0LC_0RD0LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD1RG_1RE1LF_0RB0RC_0LD0RA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18878_12 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LA0LD_0LE0RF_1RB0LB_1RE0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18878_13 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LA0LD_0LE0RF_1RB0LB_1RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18878_14 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0RF_1LE1RB_0LB1RA_0LB0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
