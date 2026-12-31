(* SBC7_15354.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15354) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15354_00 : ~halts (TM_from_str "1RB1LB_0RC1LF_1LD1RG_0LE0RB_1RB1LA_---0LE_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_15354_01 : ~halts (TM_from_str "1RB1LB_0RC1LF_1RD0LA_0RE---_1LF0LA_1LB0LG_1RG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RF_1LD0RA_0LE---_1RF0RA_1RB0RG_1LG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_15354_02 : ~halts (TM_from_str "1RB1LB_0RC1LF_1RD1LD_0RE---_1LF0LA_1LB0LG_1RG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RF_1LD1RD_0LE---_1RF0RA_1RB0RG_1LG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15354_03 : ~halts (TM_from_str "1RB1LB_0RC1LG_0LD0RC_1RE1LA_0RF0LC_1LC1LB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RG_0RD0LC_1LE1RA_0LF0RC_1RC1RB_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15354_04 : ~halts (TM_from_str "1RB1LB_0RC1LG_0RD0LA_1LE0LA_1LF---_1LB0LA_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RG_0LD0RA_1RE0RA_1RF---_1RB0RA_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15354_05 : ~halts (TM_from_str "1RB1LB_0RC1LG_0RD0LA_1LE0LA_1LF1LG_1LB---_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RG_0LD0RA_1RE0RA_1RF1RG_1RB---_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15354_06 : ~halts (TM_from_str "1RB1LB_0RC1LG_0RD0LA_1LE0LA_1LF1RA_1LB---_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RG_0LD0RA_1RE0RA_1RF1LA_1RB---_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15354_07 : ~halts (TM_from_str "1RB1LB_0RC1LG_0RD0LA_1LE1LB_1LF---_1LB0LA_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RG_0LD0RA_1RE1RB_1RF---_1RB0RA_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15354_08 : ~halts (TM_from_str "1RB1LB_0RC1LG_0RD1LC_1LE0LA_1LF---_1LB0LA_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RG_0LD1RC_1RE0RA_1RF---_1RB0RA_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15354_09 : ~halts (TM_from_str "1RB1LB_0RC1LG_0RD1LC_1LE0LA_1LF1LG_1LB---_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RG_0LD1RC_1RE0RA_1RF1RG_1RB---_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15354_10 : ~halts (TM_from_str "1RB1LB_0RC1LG_0RD1LC_1LE0LA_1LF1RA_1LB---_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RG_0LD1RC_1RE0RA_1RF1LA_1RB---_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15354_11 : ~halts (TM_from_str "1RB1LB_0RC1RD_1LD1RB_0LE---_1RB1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LD_1RD1LB_0RE---_1LB1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15354_12 : ~halts (TM_from_str "1RB1LB_0RC1RD_1LD1RE_0LE0RG_1RF0LB_0RC0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15354_13 : ~halts (TM_from_str "1RB1LB_0RC1RD_1LD1RE_0LE0RG_1RF0LB_0RC1LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_15354_14 : ~halts (TM_from_str "1RB1LB_0RC1RE_0RD1LD_1LA0RG_1LF1RC_---0LC_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.
