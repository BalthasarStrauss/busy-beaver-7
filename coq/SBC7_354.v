(* SBC7_354.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 354) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_354_00 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RA_0LE0LB_0RA0LF_1LG0LD_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LA_0RE0RB_0LA0RF_1RG0RD_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_354_01 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RD_0LE0RA_1RB1LF_0LG0RA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LD_0RE0LA_1LB1RF_0RG0LA_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_354_02 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RD_0LE0RA_1RB1LF_0LG0RE_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LD_0RE0LA_1LB1RF_0RG0LE_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_354_03 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RD_0LE0RB_1RB1LF_0LG0LE_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LD_0RE0LB_1LB1RF_0RG0RE_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_354_04 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RD_0LE0RG_1RA1LF_0LC0RD_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_354_05 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RF_0LE1RG_1LB1LC_0LA1LB_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LF_0RE1LG_1RB1RC_0RA1RB_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_354_06 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RF_0RE1LG_0LA1LF_0LD0RE_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LF_0LE1RG_0RA1RF_0RD0LE_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_354_07 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RF_0RE1LG_0LA1LF_0LD0RF_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LF_0LE1RG_0RA1RF_0RD0LF_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_354_08 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RF_0RE1LG_0LA1LF_0LD1LB_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LF_0LE1RG_0RA1RF_0RD1RB_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_354_09 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RF_0RE1LG_0LA1LF_0LD1RB_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LF_0LE1RG_0RA1RF_0RD1LB_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_354_10 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RF_0RE1LG_1LA1LF_0LD1RB_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LF_0LE1RG_1RA1RF_0RD1LB_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_354_11 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RF_1LE1LA_0RB0LD_0LG1RE_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LF_1RE1RA_0LB0RD_0RG1LE_1LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_354_12 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RF_1RE0RB_0RA0LF_1RD1LG_1RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_354_13 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RG_0LE0LD_1RA0LB_1RC1LC_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LG_0RE0RD_1LA0RB_1LC1RC_0RE1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011011 d1=001011 d1a=- *)
Lemma sbc7_354_14 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RG_1LE1LG_1LF0LD_1RF0LC_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LG_1RE1RG_1RF0RD_1LF0RC_1LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
