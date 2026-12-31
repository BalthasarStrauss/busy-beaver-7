(* SBC7_8433.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8433) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_8433_00 : ~halts (TM_from_str "1RB1LE_0LB0RC_0RD---_1RE0LE_0LF0RG_1LD1RF_1RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_8433_01 : ~halts (TM_from_str "1RB1LE_0LB0RC_0RD---_1RE0LE_0LF0RG_1LD1RF_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_8433_02 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD---_0LA0RF_1RD0LF_1LG1RB_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD---_0RA0LF_1LD0RF_1RG1LB_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_8433_03 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD---_1LA0RF_0LD0LA_1RG0LE_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD---_1RA0LF_0RD0RA_1LG0RE_0LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_8433_04 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD---_1LA0RF_0LD1RD_1RG0LE_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD---_1RA0LF_0RD1LD_1LG0RE_0LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8433_05 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD---_1LA0RF_0RF0LA_0RG0LD_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8433_06 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD---_1LA0RF_0RF0LA_0RG0LD_1LE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8433_07 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD---_1LA0RF_0RF0LA_0RG0LF_0LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_8433_08 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD---_1LA0RG_1LF0LE_1RD0LG_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD---_1RA0LG_1RF0RE_1LD0RG_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_8433_09 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD---_1LA1RF_1RA0LD_0RE0RG_1RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_8433_10 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD0LA_1LA1RF_0LD0LG_0RB0RA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_8433_11 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD0LD_1LE0LF_0RD1LF_1LC1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD0RD_1RE0RF_0LD1RF_1RC1LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_8433_12 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD0LF_0LA0RF_0LA---_1LG1RB_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD0RF_0RA0LF_0RA---_1RG1LB_1RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_8433_13 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD0LF_1LA0RF_1LC---_1LG1RB_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD0RF_1RA0LF_1RC---_1RG1LB_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_8433_14 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD0LF_1LA0RF_1LC---_1LG1RB_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD0RF_1RA0LF_1RC---_1RG1LB_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.
