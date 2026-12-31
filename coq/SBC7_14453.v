(* SBC7_14453.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14453) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14453_00 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD1LA_1LE0RF_0LB0LC_0LB1RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD1RA_1RE0LF_0RB0RC_0RB1LC_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_14453_01 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD1LA_1LE0RF_0LB0LC_0LB1RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD1RA_1RE0LF_0RB0RC_0RB1LC_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D C [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14453_02 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD1LA_1LE0RF_0LB1LC_0LB1RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD1RA_1RE0LF_0RB1RC_0RB1LC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14453_03 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD1LA_1LE0RF_0LB1LC_0LB1RC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD1RA_1RE0LF_0RB1RC_0RB1LC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14453_04 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD1LA_1LE0RF_0LB1LF_0LB1RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD1RA_1RE0LF_0RB1RF_0RB1LC_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14453_05 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD1LC_1LE0RE_0LB1RF_0LC0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD1RC_1RE0LE_0RB1LF_0RC0RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14453_06 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD1RE_1LE0RF_0LB1LA_0LB1RC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD1LE_1RE0LF_0RB1RA_0RB1LC_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14453_07 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD1RE_1LE0RF_0LB1LA_0LB1RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD1LE_1RE0LF_0RB1RA_0RB1LC_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14453_08 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LB0RA_---1LE_1RF0LG_1LD1RF_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_1RB0LA_---1RE_1LF0RG_1RD1LF_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_14453_09 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LB0RF_0RF1RE_---0LB_1RG0LC_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F D [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14453_10 : ~halts (TM_from_str "1RB0LG_1RC1LE_0LC1RD_0RE0LA_1LF0RF_0LB1RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_0RC1LD_0LE0RA_1RF0LF_0RB1LD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14453_11 : ~halts (TM_from_str "1RB0LG_1RC1LE_0RD---_1RE1RG_0LB0RF_0RC0LD_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_14453_12 : ~halts (TM_from_str "1RB0LG_1RC1LE_0RD0LD_1LE1RB_0LB1LF_0RG0LA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14453_13 : ~halts (TM_from_str "1RB0LG_1RC1LE_0RD0LE_1LE0LG_0LB0RF_0RG0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14453_14 : ~halts (TM_from_str "1RB0LG_1RC1LE_0RD0RG_1LE1RB_0LB1RF_---0LA_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
