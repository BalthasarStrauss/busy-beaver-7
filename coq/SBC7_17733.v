(* SBC7_17733.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17733) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17733_00 : ~halts (TM_from_str "1RB0LF_0LC---_1LC1RD_0RE0LF_0LF1RC_1LG0RA_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_1RC1LD_0LE0RF_0RF1LC_1RG0LA_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17733_01 : ~halts (TM_from_str "1RB0LF_0LC---_1RC0RD_1RE0LG_1LA0RG_1LD1RA_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_1LC0LD_1LE0RG_1RA0LG_1RD1LA_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17733_02 : ~halts (TM_from_str "1RB0LF_0LC---_1RG1LD_1LE0LE_0LF0RA_0RC0LA_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_1LG1RD_1RE0RE_0RF0LA_0LC0RA_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17733_03 : ~halts (TM_from_str "1RB0LF_0LC---_1RG1RD_0RE0LF_0LF1RC_1LG0RA_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_1LG1LD_0LE0RF_0RF1LC_1RG0LA_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_17733_04 : ~halts (TM_from_str "1RB0LF_0LC0LG_0RD0RB_1RE1LA_1LA0RG_1LD---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_0LD0LB_1LE1RA_1RA0LG_1RD---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D B [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17733_05 : ~halts (TM_from_str "1RB0LF_0LC0RC_0RE0RD_1RE0LG_1LA0RG_1LD---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_0LE0LD_1LE0RG_1RA0LG_1RD---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_17733_06 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA1LC_1RG0RE_1LB---_0LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA1RC_1LG0LE_1RB---_0RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17733_07 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LA0RD_1LA0LC_1RD0RA_1LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RA0LD_1RA0RC_1LD0LA_1RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_17733_08 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LD1LC_1LA0RA_1RD0RA_1LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RD1RC_1RA0LA_1LD0LA_1RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A D [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_17733_09 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LD1LC_1LA0RA_1RD1RC_1LD1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_0RD1RC_1RA0LA_1LD1LC_1RD1RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17733_10 : ~halts (TM_from_str "1RB0LF_0LC1LB_0RD0RB_1RE0LG_1LA0RB_1LD---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RB_0LD0LB_1LE0RG_1RA0LB_1RD---_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17733_11 : ~halts (TM_from_str "1RB0LF_0LC1LB_0RD0RD_1RE0LG_1LA0RB_1LD---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RB_0LD0LD_1LE0RG_1RA0LB_1RD---_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17733_12 : ~halts (TM_from_str "1RB0LF_0LC1LB_0RG0RD_1RE0LG_1LA0RB_1LD---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RB_0LG0LD_1LE0RG_1RA0LB_1RD---_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17733_13 : ~halts (TM_from_str "1RB0LF_0LC1LG_1RB0RD_1RE0LG_1LA1RB_1LD---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_1LB0LD_1LE0RG_1RA1LB_1RD---_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17733_14 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0LA_1RE---_1LA0RF_0LG0RC_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0RA_1LE---_1RA0LF_0RG0LC_1RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.
