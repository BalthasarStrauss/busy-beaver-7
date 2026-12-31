(* SBC7_15423.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15423) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15423_00 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RG_0RE0LF_1LF0RC_0LA---_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LG_0LE0RF_1RF0LC_0RA---_0LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15423_01 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RG_0RE0LF_1LF0RF_0LA0RA_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LG_0LE0RF_1RF0LF_0RA0LA_0LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15423_02 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RG_0RE0LF_1LF0RF_0LA0RA_0RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LG_0LE0RF_1RF0LF_0RA0LA_0LE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15423_03 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RG_0RE0LF_1LF0RF_0LA1LB_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LG_0LE0RF_1RF0LF_0RA1RB_0LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15423_04 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RG_0RE0LF_1LF0RF_0LA1LB_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LG_0LE0RF_1RF0LF_0RA1RB_0LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15423_05 : ~halts (TM_from_str "1RB1LC_0RC---_0RD1RE_1LE1RF_0LF0RB_1RG0LC_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15423_06 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LA_1RE1RG_0RG1RF_0RD0RB_1LG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15423_07 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LE_0LA1LE_0RF0LD_0RD1RG_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0RE_0RA1RE_0LF0RD_0LD1LG_0RC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15423_08 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LE_0LA1LE_0RF0LD_0RD1RG_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0RE_0RA1RE_0LF0RD_0LD1LG_0LC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15423_09 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LE_0LA1LE_0RF0LG_0RG1RC_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0RE_0RA1RE_0LF0RG_0LG1LC_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15423_10 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LE_0LA1RC_0RF0LG_0RG---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0RE_0RA1LC_0LF0RG_0LG---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15423_11 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LE_0LA1RC_0RF0LG_1LE0RG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0RE_0RA1LC_0LF0RG_1RE0LG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15423_12 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LE_0LA1RD_0RF0LG_0RG---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0RE_0RA1LD_0LF0RG_0LG---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15423_13 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LE_0LA1RE_0RF0LF_0RG0LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0RE_0RA1LE_0LF0RF_0LG0RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15423_14 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LE_0LA1RE_0RF0LG_0RD0RD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0RE_0RA1LE_0LF0RG_0LD0LD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
