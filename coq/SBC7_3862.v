(* SBC7_3862.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3862) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3862_00 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RE_1LE0RC_1RB0LF_1LG1LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LE_1RE0LC_1LB0RF_1RG1RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_3862_01 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RG_0LE0RA_1RB1LF_1LD0RG_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LG_0RE0LA_1LB1RF_1RD0LG_1RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_3862_02 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RG_0LE0RA_1RB1LF_1LD1LB_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LG_0RE0LA_1LB1RF_1RD1RB_1RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=00 d1=10 d1a=1 *)
Lemma sbc7_3862_03 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RG_1RE0LE_1LF1RD_0LD0LA_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LG_1LE0RE_1RF1LD_0RD0RA_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F F (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0] [1;0] [1;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3862_04 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LE_0RE0LA_1LF0RG_0LC0LB_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD1RE_0LE0RA_1RF0LG_0RC0RB_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3862_05 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LE_0RE0LA_1LF0RG_0LC0LB_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD1RE_0LE0RA_1RF0LG_0RC0RB_0RC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3862_06 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LE_0RE0LB_1LF0RF_0LC1RG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD1RE_0LE0RB_1RF0LF_0RC1LG_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3862_07 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LE_0RE0LG_1LF0RF_0LC0LB_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD1RE_0LE0RG_1RF0LF_0RC0RB_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_3862_08 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LE_0RE1RC_1LF0RG_0LC0LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD1RE_0LE1LC_1RF0LG_0RC0RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;0;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3862_09 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LE_1LE0RC_0RF0LF_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD1RE_1RE0LC_0LF0RF_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_3862_10 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RB_1RE1RA_1LD0LF_0LC1LG_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_3862_11 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RB_1RE1RA_1LD0LF_0RC1LG_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_3862_12 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RB_1RE1RA_1LD0LF_1RC1LG_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_3862_13 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RE_0LE0RA_0LF1LF_1LG0RA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD1LE_0RE0LA_0RF1RF_1RG0LA_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_3862_14 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RE_0LE0RA_1RG1LF_1LG0RA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD1LE_0RE0LA_1LG1RF_1RG0LA_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
