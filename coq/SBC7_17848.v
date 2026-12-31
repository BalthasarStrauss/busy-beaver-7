(* SBC7_17848.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17848) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17848_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA---_1LF1LE_0RG0RG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA---_1RF1RE_0LG0LG_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17848_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA0RA_0LF0LA_0RG---_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA0LA_0RF0RA_0LG---_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17848_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA0RA_1LF0LA_0RG---_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA0LA_1RF0RA_0LG---_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17848_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA1LF_1RC0LF_0RC---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA1RF_1LC0RF_0LC---_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17848_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1RA0LF_1RA---_1LD1LC_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1LA0RF_1LA---_1RD1RC_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17848_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1RA0LF_1RA---_1LD1LC_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1LA0RF_1LA---_1RD1RC_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17848_06 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RE0LD_1LA---_0LF1LE_0RA0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LE0RD_1RA---_0RF1RE_0LA0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17848_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RE0LD_1LA---_0LF1LE_0RA0RC_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LE0RD_1RA---_0RF1RE_0LA0LC_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17848_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RE0LD_1LA---_0LF1LE_0RA0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LE0RD_1RA---_0RF1RE_0LA0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17848_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RE0LD_1LA---_0LF1LE_1RE0RA_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LE0RD_1RA---_0RF1RE_1LE0LA_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17848_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RE0LD_1LA---_0LF1LE_1RE0RA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LE0RD_1RA---_0RF1RE_1LE0LA_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17848_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RE0LD_1LA---_1LF1LE_0RG0RB_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LE0RD_1RA---_1RF1RE_0LG0LB_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17848_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RE0LD_1LA---_1LF1LE_0RG0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LE0RD_1RA---_1RF1RE_0LG0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17848_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RE0LD_1LA0RA_0LF0LA_0RA---_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LE0RD_1RA0LA_0RF0RA_0LA---_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_17848_14 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA1LD_1LA---_0RA1RF_1LC0RA_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA1RD_1RA---_0LA1LF_1RC0LA_0RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [1] [1] [0;1] [1] [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.
