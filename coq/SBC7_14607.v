(* SBC7_14607.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14607) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14607_00 : ~halts (TM_from_str "1RB0RC_0LA1LB_1RD0LG_1LE0RB_0RB0LF_1LC---_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RB_1LD0RG_1RE0LB_0LB0RF_1RC---_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14607_01 : ~halts (TM_from_str "1RB0RC_0LA1LB_1RD0LG_1LE0RB_0RB0LF_1LC---_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RB_1LD0RG_1RE0LB_0LB0RF_1RC---_0RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14607_02 : ~halts (TM_from_str "1RB0RC_0LA1LB_1RD0LG_1LE0RB_0RC0LF_1LC---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RB_1LD0RG_1RE0LB_0LC0RF_1RC---_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14607_03 : ~halts (TM_from_str "1RB0RC_0LA1LB_1RD0LG_1LE0RB_0RC0LF_1LC---_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RB_1LD0RG_1RE0LB_0LC0RF_1RC---_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14607_04 : ~halts (TM_from_str "1RB0RC_0LA1LB_1RD0LG_1LE0RB_0RC0LF_1LC---_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RB_1LD0RG_1RE0LB_0LC0RF_1RC---_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14607_05 : ~halts (TM_from_str "1RB0RC_0LA1LB_1RD0LG_1LE0RB_1RB0LF_1LC---_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RB_1LD0RG_1RE0LB_1LB0RF_1RC---_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14607_06 : ~halts (TM_from_str "1RB0RC_0LA1LB_1RD0LG_1LE0RB_1RB0LF_1LC---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RB_1LD0RG_1RE0LB_1LB0RF_1RC---_0RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14607_07 : ~halts (TM_from_str "1RB0RC_0LA1LB_1RD0LG_1LE0RB_1RB0LF_1LC---_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RB_1LD0RG_1RE0LB_1LB0RF_1RC---_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14607_08 : ~halts (TM_from_str "1RB0RC_0LA1LB_1RD1LE_0RE0RB_0LF0LG_1LC0LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RB_1LD1RE_0LE0LB_0RF0RG_1RC0RF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_14607_09 : ~halts (TM_from_str "1RB0RC_0LA1LC_1RD0LB_0RE0LG_1LF1RB_1LD---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RC_1LD0RB_0LE0RG_1RF1LB_1RD---_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D B [0] [1] [1;0;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;0;0;1;0;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14607_10 : ~halts (TM_from_str "1RB0RC_0LA1LC_1RD0LB_1LE0RG_1LC0LF_0LE---_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RC_1LD0RB_1RE0LG_1RC0RF_0RE---_0LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14607_11 : ~halts (TM_from_str "1RB0RC_0LA1LC_1RD0LG_1LE1RB_0RB0LF_1LC---_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RC_1LD0RG_1RE1LB_0LB0RF_1RC---_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14607_12 : ~halts (TM_from_str "1RB0RC_0LA1LC_1RD0LG_1LE1RB_0RB0LF_1LC---_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RC_1LD0RG_1RE1LB_0LB0RF_1RC---_0RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14607_13 : ~halts (TM_from_str "1RB0RC_0LA1LC_1RD0LG_1LE1RB_0RB0LF_1LC---_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RC_1LD0RG_1RE1LB_0LB0RF_1RC---_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14607_14 : ~halts (TM_from_str "1RB0RC_0LA1LC_1RD0LG_1LE1RB_0RB0LF_1LC---_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RC_1LD0RG_1RE1LB_0LB0RF_1RC---_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
