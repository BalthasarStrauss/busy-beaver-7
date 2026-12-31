(* SBC7_15205.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15205) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15205_00 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB0LD_1LC1RB_1RF1RF_0RC0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15205_01 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB0LD_1LC1RD_1LB1RF_0RC0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15205_02 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB0LD_1LC1RD_1RF0LB_0RC0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15205_03 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB0LD_1LC1RD_1RF1RF_0RC0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15205_04 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB1LD_0RE1LD_1RF0LB_0RC0RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15205_05 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB1LD_1LA0RF_0RF0RB_1RA0LB_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15205_06 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB1LD_1LA0RF_1RC0RB_1LG0LF_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15205_07 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RC0LD_1LE1RE_0RF0LD_0RA0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15205_08 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RC0LD_1LE1RE_0RF0LD_0RA0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15205_09 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RD0LC_1LB0RF_0LD1LD_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15205_10 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RE0LD_1LA---_0LF0LA_0LC0RA_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1LE0RD_1RA---_0RF0RA_0RC0LA_1RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15205_11 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RE0LD_1LA---_0LF0LA_0LC0RA_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1LE0RD_1RA---_0RF0RA_0RC0LA_1RE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15205_12 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RE0LD_1LA---_0LF1LA_0LC0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1LE0RD_1RA---_0RF1RA_0RC0LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15205_13 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RE0LD_1LA---_0LF1LA_0LC0RA_0LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1LE0RD_1RA---_0RF1RA_0RC0LA_0RF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15205_14 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RE0LD_1LA---_0LF1LA_0LC0RG_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1LE0RD_1RA---_0RF1RA_0RC0LG_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
