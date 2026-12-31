(* SBC7_14133.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14133) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14133_00 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LA0RD_1RE0RG_1LA0RG_1LD---_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0RA0LD_1LE0LG_1RA0LG_1RD---_0LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14133_01 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LA0RD_1RE0RG_1LA1RB_1RG---_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0RA0LD_1LE0LG_1RA1LB_1LG---_0RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14133_02 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LB0RD_1RE0LG_1LA1RB_1RC---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0RB0LD_1LE0RG_1RA1LB_1LC---_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14133_03 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LE0RD_1RE0LG_1LA1RB_1LD---_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0RE0LD_1LE0RG_1RA1LB_1RD---_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14133_04 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LG0RD_1RE0LC_1LA1RB_1LD---_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0RG0LD_1LE0RC_1RA1LB_1RD---_0LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14133_05 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LG0RD_1RE0LC_1LA1RB_1LD---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0RG0LD_1LE0RC_1RA1LB_1RD---_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14133_06 : ~halts (TM_from_str "1RB0LF_0LC1LD_0RD0RB_1RE0LG_1LA1RB_1LD---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0LD0LB_1LE0RG_1RA1LB_1RD---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14133_07 : ~halts (TM_from_str "1RB0LF_0LC1LD_0RD0RB_1RE0LG_1LA1RB_1LD---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0LD0LB_1LE0RG_1RA1LB_1RD---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14133_08 : ~halts (TM_from_str "1RB0LF_0LC1LD_0RD0RB_1RE0LG_1LA1RB_1LD---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0LD0LB_1LE0RG_1RA1LB_1RD---_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14133_09 : ~halts (TM_from_str "1RB0LF_0LC1LD_1LD0RD_1RE0LG_1LA1RB_0RB---_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_1RD0LD_1LE0RG_1RA1LB_0LB---_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14133_10 : ~halts (TM_from_str "1RB0LF_0LC1LD_1LD0RD_1RE0LG_1LA1RB_0RB---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_1RD0LD_1LE0RG_1RA1LB_0LB---_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_14133_11 : ~halts (TM_from_str "1RB0LF_0LC1LD_1LF0RD_1RE0LC_1LF0RG_1LD1LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_1RF0LD_1LE0RC_1RF0LG_1RD1RF_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14133_12 : ~halts (TM_from_str "1RB0LF_0LC1LD_1RB0RD_1RE0LG_1LA1RB_1LD---_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_1LB0LD_1LE0RG_1RA1LB_1RD---_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14133_13 : ~halts (TM_from_str "1RB0LF_0LC1LD_1RC0RD_1RE0LG_1LA1RB_1LD---_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_1LC0LD_1LE0RG_1RA1LB_1RD---_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14133_14 : ~halts (TM_from_str "1RB0LF_0LC1LD_1RE0RD_1RE0LG_1LA1RB_1LD---_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_1LE0LD_1LE0RG_1RA1LB_1RD---_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
