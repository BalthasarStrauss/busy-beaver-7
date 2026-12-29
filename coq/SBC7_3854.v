(* SBC7_3854.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3854) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3854_00 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RG_0RE1LG_1RC1LF_0LD0RA_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LG_0LE1RG_1LC1RF_0RD0LA_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3854_01 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RG_0RE1LG_1RC1LF_0LD0RA_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LG_0LE1RG_1LC1RF_0RD0LA_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3854_02 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RG_0RE1LG_1RC1LF_0LD1RC_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LG_0LE1RG_1LC1RF_0RD1LC_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3854_03 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RG_0RE1LG_1RC1LF_0LD1RC_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LG_0LE1RG_1LC1RF_0RD1LC_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_3854_04 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RG_1LE1RD_0LA1RA_1LC0LD_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LG_1RE1LD_0RA1LA_1RC0RD_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_3854_05 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RG_1LE1RD_0LA1RA_1LC0LD_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LG_1RE1LD_0RA1LA_1RC0RD_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3854_06 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1LF_1LE1RG_0LA0RF_0RD1LE_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3854_07 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RC_0RE0RF_0LA1LF_0LG0LA_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD1LC_0LE0LF_0RA1RF_0RG0RA_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3854_08 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RC_1LE0RG_0RG0RF_1LG0RA_0LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3854_09 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RD_0RE0LA_1LF0RF_0LG1LB_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD1LD_0LE0RA_1RF0LF_0RG1RB_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3854_10 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RE_0LE0RA_0RG1RF_1LD---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_3854_11 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RE_0LE0RA_1RF1LD_0LG0RB_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_3854_12 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RE_0LE0RA_1RF1LD_0LG0RG_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_3854_13 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RE_0LE0RA_1RF1LD_1LG1RB_0LE1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_3854_14 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RE_0LE0RA_1RF1LD_1LG1RB_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
