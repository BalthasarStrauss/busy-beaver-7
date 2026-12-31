(* SBC7_14131.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14131) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14131_00 : ~halts (TM_from_str "1RB0LF_0LC1LB_0RD0RD_1RE0LG_1LA0RB_1LD---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RB_0LD0LD_1LE0RG_1RA0LB_1RD---_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14131_01 : ~halts (TM_from_str "1RB0LF_0LC1LB_0RG0RD_1RE0LG_1LA0RB_1LD---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RB_0LG0LD_1LE0RG_1RA0LB_1RD---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14131_02 : ~halts (TM_from_str "1RB0LF_0LC1LB_0RG0RD_1RE0LG_1LA0RB_1LD---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RB_0LG0LD_1LE0RG_1RA0LB_1RD---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_14131_03 : ~halts (TM_from_str "1RB0LF_0LC1LB_1LF0LD_0RE---_0LC0RF_1RG0LE_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RB_1RF0RD_0LE---_0RC0LF_1LG0RE_0LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14131_04 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RB0RD_1RE0LG_1LA0RB_1LD---_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RB_1LB0LD_1LE0RG_1RA0LB_1RD---_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14131_05 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RB0RD_1RE0LG_1LA0RB_1LD---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RB_1LB0LD_1LE0RG_1RA0LB_1RD---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14131_06 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RB0RD_1RE0LG_1LA0RB_1LD---_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RB_1LB0LD_1LE0RG_1RA0LB_1RD---_0RA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14131_07 : ~halts (TM_from_str "1RB0LF_0LC1LC_0LA0RD_1RE1LB_1LA1RB_0LG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RC_0RA0LD_1LE1RB_1RA1LB_0RG---_1LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [1] [0] [1;0] [0] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14131_08 : ~halts (TM_from_str "1RB0LF_0LC1LC_0LA0RD_1RE1LB_1LA1RB_1LG---_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RC_0RA0LD_1LE1RB_1RA1LB_1RG---_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14131_09 : ~halts (TM_from_str "1RB0LF_0LC1LC_0LA0RD_1RE1LB_1LA1RB_1LG---_1RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RC_0RA0LD_1LE1RB_1RA1LB_1RG---_1LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14131_10 : ~halts (TM_from_str "1RB0LF_0LC1LC_0LA0RD_1RE1LB_1LA1RB_1LG---_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RC_0RA0LD_1LE1RB_1RA1LB_1RG---_1LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14131_11 : ~halts (TM_from_str "1RB0LF_0LC1LD_---0RD_1RE0LG_1LA1RB_1LD---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_---0LD_1LE0RG_1RA1LB_1RD---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14131_12 : ~halts (TM_from_str "1RB0LF_0LC1LD_---0RD_1RE0LG_1LA1RB_1LD---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_---0LD_1LE0RG_1RA1LB_1RD---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14131_13 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LA0RD_1RE0LC_1LA0LG_1LD---_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0RA0LD_1LE0RC_1RA0RG_1RD---_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14131_14 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LA0RD_1RE0LC_1LA0LG_1LD---_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0RA0LD_1LE0RC_1RA0RG_1RD---_1LB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
