(* SBC7_17334.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17334) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17334_00 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RA_1LE1RD_---1LF_1RD0LG_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0LA_1RE1LD_---1RF_1LD0RG_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=- *)
Lemma sbc7_17334_01 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RA_1LE1RE_0RF0LC_0RC1LG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_17334_02 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RE_0RC1LE_1RF0LA_1RA0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_17334_03 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RE_0RC1LE_1RF0LA_1RG0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000000 d1=000010 d1a=1 *)
Lemma sbc7_17334_04 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RE_1LC0LB_1LF0RB_1RA---_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0LE_1RC0RB_1RF0LB_1LA---_1LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [0] [1] [0] [0;0;0;0;0;0] [0;0;0;0;1;0] [1;1;1;1;1;1] [1] [0;0;0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17334_05 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RF_---1LE_1LF1LA_1RA0RD_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17334_06 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_---1LE_1LF0LD_1RA0RD_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17334_07 : ~halts (TM_from_str "1RB1RG_1RC0LD_1RD0RF_1LE0RB_1LC0LE_0RA0RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17334_08 : ~halts (TM_from_str "1RB1RG_1RC0LD_1RD1LB_0RE1RF_1LF0RA_0LC---_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [0] [0] [1;1;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17334_09 : ~halts (TM_from_str "1RB1RG_1RC0LD_1RD1LC_0LE1RF_---1LB_0LE0RA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17334_10 : ~halts (TM_from_str "1RB1RG_1RC0LD_1RD1LC_0LE1RF_---1LB_0LE0RA_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17334_11 : ~halts (TM_from_str "1RB1RG_1RC0LD_1RD1LC_0LE1RF_---1LB_0LE1LA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17334_12 : ~halts (TM_from_str "1RB1RG_1RC0LD_1RD1RB_0RE0RC_1RF0LF_0LA1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17334_13 : ~halts (TM_from_str "1RB1RG_1RC0LD_1RD1RG_1RE---_0LF0RA_0LA1LF_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17334_14 : ~halts (TM_from_str "1RB1RG_1RC0LE_0LC1RD_1RE---_1LF0RB_1LA0LA_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
