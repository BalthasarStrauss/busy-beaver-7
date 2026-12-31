(* SBC7_17247.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17247) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_17247_00 : ~halts (TM_from_str "1RB1RG_0LC1LD_0LE0RD_1LB1RF_1RF0RD_1RA1RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_17247_01 : ~halts (TM_from_str "1RB1RG_0LC1LD_1LA1LB_1RE0RD_0RF1RB_1LF0LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RD_1RA1RB_1LE0LD_0LF1LB_1RF0RA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A B [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17247_02 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RF0LD_0RE0LD_1LB0RF_0RA---_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17247_03 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RF0LD_0RE0LD_1LB0RF_0RA---_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_17247_04 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RF0LD_1LE1LB_0LC0LE_0RA---_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RD_1LF0RD_1RE1RB_0RC0RE_0LA---_0RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17247_05 : ~halts (TM_from_str "1RB1RG_0LC1LE_0LB1LD_0RB0LB_1LF---_1RA0RB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17247_06 : ~halts (TM_from_str "1RB1RG_0LC1LE_0LB1RD_0LB---_1LF0LD_1RA0RB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17247_07 : ~halts (TM_from_str "1RB1RG_0LC1LE_0LC1LD_0RB0LB_1LF---_1RA0RB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17247_08 : ~halts (TM_from_str "1RB1RG_0LC1LE_0LC1LD_0RB0LB_1LF---_1RA0RC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17247_09 : ~halts (TM_from_str "1RB1RG_0LC1LE_0LC1LD_0RB0LC_1LF---_1RA0RB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17247_10 : ~halts (TM_from_str "1RB1RG_0LC1LE_0LC1LD_0RB0LC_1LF---_1RA0RC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17247_11 : ~halts (TM_from_str "1RB1RG_0LC1LE_0LC1RD_0LB---_1LF0LD_1RA0RB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17247_12 : ~halts (TM_from_str "1RB1RG_0LC1LE_0LD1RD_0LB---_1LF0LD_1RA0RB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17247_13 : ~halts (TM_from_str "1RB1RG_0LC1LE_0RA1LD_1LB1LE_0LC1LF_1RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RE_0LA1RD_1RB1RE_0RC1RF_1LG---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17247_14 : ~halts (TM_from_str "1RB1RG_0LC1LE_0RD1RD_0LB---_1LF0LD_1RA0RB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
