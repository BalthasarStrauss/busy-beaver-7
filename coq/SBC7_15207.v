(* SBC7_15207.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15207) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_15207_00 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LD_0RE1LB_1LF1LF_1RA0RB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_15207_01 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0RD_0LF0LE_0RB1LC_1RG0LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15207_02 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0RD_0LF0LE_0RB1LC_1RG1RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_15207_03 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE0LD_1RC1RD_1RC0LF_1RG1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15207_04 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE0RD_0RB0LB_1RD1RB_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15207_05 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE0RD_0RB0LB_1RD1RG_0RC0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15207_06 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE0RD_0RB0LB_1RD1RG_0RC1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15207_07 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE0RD_0RB0LB_1RD1RG_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15207_08 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE0RD_0RB1LC_0LF0LD_1RG1RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15207_09 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE0RD_1RB1LC_0LF0LD_1RG1RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_15207_10 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE0RD_1RD1LC_0LF1LB_1RG0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F G [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15207_11 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE1RD_---0RB_1RA1LA_1RG1RC_0LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15207_12 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE1RD_---0RB_1RA1LA_1RG1RC_1LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15207_13 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LF0LD_1LE0LD_1LA1LF_0RA0LB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RF0RD_1RE0RD_1RA1RF_0LA0RB_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15207_14 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LF0LD_1LE0LD_1LC1LF_0RA0LB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RF0RD_1RE0RD_1RC1RF_0LA0RB_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
