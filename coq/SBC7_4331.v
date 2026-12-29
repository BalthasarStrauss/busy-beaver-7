(* SBC7_4331.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4331) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=110011 d1a=11 *)
Lemma sbc7_4331_00 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RG_1LE1RE_0LA0LF_1LE0RA_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LG_1RE1LE_0RA0RF_1RE0LA_1RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;0;1;1] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4331_01 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RA_0RE1LC_1LF1RD_0LA0LF_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LA_0LE1RC_1RF1LD_0RA0RF_1LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4331_02 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RC_0LE0RG_0RA1LF_0LA1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LC_0RE0LG_0LA1RF_0RA1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4331_03 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RC_1LE0RF_1RB1LF_0LE0LA_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LC_1RE0LF_1LB1RF_0RE0RA_1RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4331_04 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RC_1LE0RF_1RB1LF_0LE0LA_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LC_1RE0LF_1LB1RF_0RE0RA_1RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4331_05 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RC_1LE0RF_1RB1LF_0LE0LA_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LC_1RE0LF_1LB1RF_0RE0RA_1RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=110011 d1a=11 *)
Lemma sbc7_4331_06 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RC_1LE1LF_0LA0LD_0LA0RF_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LC_1RE1RF_0RA0RD_0RA0LF_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;0;1;1] [1;1;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=111 *)
Lemma sbc7_4331_07 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RD_1RE0RF_0LA1LE_0LB1RB_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LD_1LE0LF_0RA1RE_0RB1LB_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_4331_08 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RD_1RE0RF_0LA1LE_0LB1RB_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LD_1LE0LF_0RA1RE_0RB1LB_1RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=111 *)
Lemma sbc7_4331_09 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RD_1RE0RF_0LA1LE_0LF1RB_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LD_1LE0LF_0RA1RE_0RF1LB_1RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_4331_10 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RD_1RE0RF_0LA1LE_1LD1RB_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LD_1LE0LF_0RA1RE_1RD1LB_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_4331_11 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RD_1RE0RF_0LA1LE_1LD1RB_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LD_1LE0LF_0RA1RE_1RD1LB_1RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_4331_12 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RD_1RE0RF_0LA1LE_1LD1RB_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LD_1LE0LF_0RA1RE_1RD1LB_1RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_4331_13 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RD_1RE0RF_0LA1LE_1LG1RB_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LD_1LE0LF_0RA1RE_1RG1LB_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4331_14 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RD_1RE0RF_0LA1LE_1LG1RB_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LD_1LE0LF_0RA1RE_1RG1LB_1RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.
