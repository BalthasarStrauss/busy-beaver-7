(* SBC7_20189.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20189) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20189_00 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LA0RF_0LE1LE_1LA0LD_0RB0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20189_01 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LA1RE_---0LC_1LD0RF_1RC1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20189_02 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LA1RE_---0LC_1LD0RF_1RC1RG_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20189_03 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LD0RB_1LA0LE_1LF1LC_---0LG_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LB_1RD0LB_1RA0RE_1RF1RC_---0RG_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20189_04 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LD0RB_1LA0LE_1LF1LC_---0LG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LB_1RD0LB_1RA0RE_1RF1RC_---0RG_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20189_05 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LD1RD_0RF0LE_1LA1LD_1RC0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20189_06 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LD1RD_0RF0LE_1LA1LD_1RC0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20189_07 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LD1RF_0RF0LE_1LA1LD_0RB0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20189_08 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LD1RF_1LB0LE_1LA1LD_0RB0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20189_09 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LD1RF_1LB0LE_1LA1LD_0RB1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20189_10 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LD1RF_1RB0LE_1LA1LD_0RB0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20189_11 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LD1RF_1RB0LE_1LA1LD_0RB1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20189_12 : ~halts (TM_from_str "1RB1RD_1RC1RC_1LD0RA_1LF0RE_---0RC_1RC1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20189_13 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LA---_0RA0RE_0LF0RA_0LG1LF_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20189_14 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LB---_0RA0RE_0LF0RA_0LG1LF_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
