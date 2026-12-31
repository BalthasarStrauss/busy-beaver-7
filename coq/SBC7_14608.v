(* SBC7_14608.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14608) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14608_00 : ~halts (TM_from_str "1RB0RC_0LA1LC_1RD0LG_1LE1RB_0RC0LF_1LC---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RC_1LD0RG_1RE1LB_0LC0RF_1RC---_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14608_01 : ~halts (TM_from_str "1RB0RC_0LA1LC_1RD0LG_1LE1RB_0RC0LF_1LC---_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RC_1LD0RG_1RE1LB_0LC0RF_1RC---_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14608_02 : ~halts (TM_from_str "1RB0RC_0LA1LC_1RD0LG_1LE1RB_0RC0LF_1LC---_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RC_1LD0RG_1RE1LB_0LC0RF_1RC---_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14608_03 : ~halts (TM_from_str "1RB0RC_0LA1LC_1RD0LG_1LE1RB_0RC0LF_1LC---_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RC_1LD0RG_1RE1LB_0LC0RF_1RC---_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14608_04 : ~halts (TM_from_str "1RB0RC_0LA1LC_1RD0LG_1LE1RB_1RB0LF_1LC---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RC_1LD0RG_1RE1LB_1LB0RF_1RC---_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14608_05 : ~halts (TM_from_str "1RB0RC_0LA1LC_1RD0LG_1LE1RB_1RB0LF_1LC---_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RC_1LD0RG_1RE1LB_1LB0RF_1RC---_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14608_06 : ~halts (TM_from_str "1RB0RC_0LA1LC_1RD0LG_1LE1RB_1RB0LF_1LC---_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RC_1LD0RG_1RE1LB_1LB0RF_1RC---_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14608_07 : ~halts (TM_from_str "1RB0RC_0LA1LC_1RD1LE_1LC0RB_1LF0LG_0LD0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RC_1LD1RE_1RC0LB_1RF0RG_0RD0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14608_08 : ~halts (TM_from_str "1RB0RC_0LA1LC_1RD1LE_1LC0RB_1LF1LG_0LD0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RC_1LD1RE_1RC0LB_1RF1RG_0RD0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14608_09 : ~halts (TM_from_str "1RB0RC_0LA1LD_1LD---_0LE0RD_1RA1LF_0LG1LA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RD_1RD---_0RE0LD_1LA1RF_0RG1RA_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14608_10 : ~halts (TM_from_str "1RB0RC_0LA1LD_1LD---_0LE0RD_1RF1LG_1RB0LD_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RD_1RD---_0RE0LD_1LF1RG_1LB0RD_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14608_11 : ~halts (TM_from_str "1RB0RC_0LA1LD_1LD1RF_0LE1RG_0LF0RB_1RF1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14608_12 : ~halts (TM_from_str "1RB0RC_0LA1LD_1LD1RF_0LE1RG_0LF0RC_1RF1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14608_13 : ~halts (TM_from_str "1RB0RC_0LA1LD_1LD1RF_0LE1RG_0LF1RB_1RF1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_14608_14 : ~halts (TM_from_str "1RB0RC_0LA1LD_1RD---_0RE0RA_1LF0LE_0LG0LF_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RD_1LD---_0LE0LA_1RF0RE_0RG0RF_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F G [1] [1] [0;1;0] [1] [0;1;0;0;0;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;0;1] 15000%N. Qed.
