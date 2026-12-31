(* SBC7_19538.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19538) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19538_00 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RF0LD_0LE1LB_1RF0LA_0RA0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19538_01 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RF0LD_0LE1LG_1RC0LA_1RB0RC_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19538_02 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RF0LD_0LE1RD_1RC0LA_1RB0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19538_03 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RF0LD_0LE1RD_1RC0LA_1RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19538_04 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RF0LD_0LE1RD_1RF0LA_0RA0LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19538_05 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RF0LD_0LE1RD_1RF0LA_0RA0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19538_06 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RF0LD_0LE1RD_1RF0LA_0RA0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19538_07 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RF0LD_1LA0LF_0LE0RA_0RD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LE_0LF0RD_1RA0RF_0RE0LA_0LD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19538_08 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RG0LD_0LE0LA_1RF0LA_0RA---_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19538_09 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RG0LD_0LE0LA_1RF0LA_0RA---_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19538_10 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RG0LD_0LE0LA_1RF0LA_0RA---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19538_11 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RG0LD_0LE0LA_1RF0LA_0RA---_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19538_12 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RG0LD_0LE0LA_1RF0LA_0RA---_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19538_13 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RG0LD_0LE0LA_1RF0LA_0RG---_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19538_14 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RG0LD_0LE0LC_1RF0LA_0RA---_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [0] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.
