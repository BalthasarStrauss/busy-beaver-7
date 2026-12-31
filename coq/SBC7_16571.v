(* SBC7_16571.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16571) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16571_00 : ~halts (TM_from_str "1RB1LG_1RC0LF_0LD0LF_1RB0RE_1LF---_0LA0RD_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RF_0RD0RF_1LB0LE_1RF---_0RA0LD_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16571_01 : ~halts (TM_from_str "1RB1LG_1RC0LF_0LD0LF_1RC0RE_1LF---_0LA0RA_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RF_0RD0RF_1LC0LE_1RF---_0RA0LA_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16571_02 : ~halts (TM_from_str "1RB1LG_1RC0LF_0LD1LF_0LA0RE_1LF---_0LA0RF_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RF_0RD1RF_0RA0LE_1RF---_0RA0LF_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16571_03 : ~halts (TM_from_str "1RB1LG_1RC0LF_0LD1LF_0RC0RE_1LF---_0LA0RF_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RF_0RD1RF_0LC0LE_1RF---_0RA0LF_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16571_04 : ~halts (TM_from_str "1RB1LG_1RC0LF_0LD1LF_1LA0RE_1LF---_0LA0RF_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RF_0RD1RF_1RA0LE_1RF---_0RA0LF_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16571_05 : ~halts (TM_from_str "1RB1LG_1RC0LF_0LD1LG_0RG0RE_1LF---_0LA1LD_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RF_0RD1RG_0LG0LE_1RF---_0RA1RD_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16571_06 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD0LA_1RF0LE_1RA1LC_0RA0LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RF_1RD0RA_1LF0RE_1LA1RC_0LA0RD_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16571_07 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD0LF_0RB0RE_---1LF_0LA0RA_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RF_1RD0RF_0LB0LE_---1RF_0RA0LA_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16571_08 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD0RA_0LG1LE_0LA1RB_---0LB_1RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16571_09 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD0RC_0LA1LE_0LF0LB_0RF0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RF_1RD0LC_0RA1RE_0RF0RB_0LF0RA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16571_10 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD0RC_0LA1LE_0LF0LB_0RF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RF_1RD0LC_0RA1RE_0RF0RB_0LF0RA_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16571_11 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD0RC_0LA1LE_0RF0LB_0RF0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RF_1RD0LC_0RA1RE_0LF0RB_0LF0RA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16571_12 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD0RC_0LA1LE_0RF0LB_0RF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RF_1RD0LC_0RA1RE_0LF0RB_0LF0RA_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16571_13 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD1LF_---0RE_0RC1LF_0LA0RF_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RF_1RD1RF_---0LE_0LC1RF_0RA0LF_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16571_14 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD1LF_0RB0RE_---1LF_0LA0RF_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RF_1RD1RF_0LB0LE_---1RF_0RA0LF_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
