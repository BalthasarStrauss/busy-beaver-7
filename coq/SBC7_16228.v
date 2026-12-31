(* SBC7_16228.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16228) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16228_00 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RC_1LA0RF_0LA0LF_1LB0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LC_1RA0LF_0RA0RF_1RB0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16228_01 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RD_1LA0LF_1LF1LB_0RD0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LD_1RA0RF_1RF1RB_0LD0LA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16228_02 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RD_1LA0LF_1LF1LB_1RB0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LD_1RA0RF_1RF1RB_1LB0LA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16228_03 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RE_0LA---_1LF1LF_0LB1RB_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LE_0RA---_1RF1RF_0RB1LB_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1;0;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16228_04 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RF_0LA---_0LB0RC_0RC1LE_0RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LF_0RA---_0RB0LC_0LC1RE_0LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16228_05 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RF_0LA0LD_0LB0RC_0RC1RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LF_0RA0RD_0RB0LC_0LC1LD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_16228_06 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RF_0LA0RA_0LB0LF_0RC0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LF_0RA0LA_0RB0RF_0LC0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F E G [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_16228_07 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RF_0LA0RA_0LB0RA_0RC0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LF_0RA0LA_0RB0LA_0LC0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F E G [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16228_08 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RF_0LA0RA_0LB0RC_0RC0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LF_0RA0LA_0RB0LC_0LC0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16228_09 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RF_0LA0RA_0LB1RF_0RC0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LF_0RA0LA_0RB1LF_0LC0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16228_10 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RF_0LA0RA_0LF1LA_0RC0LD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LF_0RA0LA_0RF1RA_0LC0RD_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16228_11 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RF_0LA0RB_0LA1RB_0RD0LA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16228_12 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RG_0LA---_0LF0RB_0RC0LD_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LG_0RA---_0RF0LB_0LC0RD_0LC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16228_13 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD0LB_0RE0LF_1LF0LB_0LA0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1LD0RB_0LE0RF_1RF0RB_0RA0LA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_16228_14 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD0LB_1LA1RF_0LF---_1RB0LC_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.
