(* SBC7_19915.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19915) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19915_00 : ~halts (TM_from_str "1RB1LF_1RC---_0LD0RF_0LA0RE_1LB0LC_1LD0RG_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0RD0LF_0RA0LE_1RB0RC_1RD0LG_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19915_01 : ~halts (TM_from_str "1RB1LF_1RC---_0LD0RF_0LA0RE_1LB0LC_1LD0RG_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0RD0LF_0RA0LE_1RB0RC_1RD0LG_1RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19915_02 : ~halts (TM_from_str "1RB1LF_1RC---_0LD0RF_0LA1RE_1LD0RE_0LC0RG_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0RD0LF_0RA1LE_1RD0LE_0RC0LG_1RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_19915_03 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LD_1RE0RA_0LA0LG_0LE0RF_1RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [1] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19915_04 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LE_1LE0RG_0LA0RG_0LC0LB_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD0RE_1RE0LG_0RA0LG_0RC0RB_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19915_05 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LE_1LE0RG_0LA1RC_0LC0LB_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD0RE_1RE0LG_0RA1LC_0RC0RB_1RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19915_06 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LE_1LE0RG_0LA1RC_0LC0RG_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD0RE_1RE0LG_0RA1LC_0RC0LG_1RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19915_07 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LE_1LE0RG_0LA1RC_0LC1LB_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD0RE_1RE0LG_0RA1LC_0RC1RB_1RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19915_08 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LE_1LE0RG_0LA1RC_0LC1LD_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD0RE_1RE0LG_0RA1LC_0RC1RD_1RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19915_09 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LE_1LE1LB_0LA1RG_0LC1RG_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD0RE_1RE1RB_0RA1LG_0RC1LG_0LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19915_10 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LE_1LE1LB_0LF0RA_0LG0LA_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD0RE_1RE1RB_0RF0LA_0RG0RA_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [1;0;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19915_11 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LE_1LE1LG_0LA1RC_0LC1RD_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD0RE_1RE1RG_0RA1LC_0RC1LD_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19915_12 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LE_1LE1RG_0LA1RC_0LC0LB_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD0RE_1RE1LG_0RA1LC_0RC0RB_0RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19915_13 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LE_1LE1RG_0LA1RC_0LC0LB_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD0RE_1RE1LG_0RA1LC_0RC0RB_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19915_14 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LE_1LE1RG_0LA1RC_0LC0LB_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD0RE_1RE1LG_0RA1LC_0RC0RB_1RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
