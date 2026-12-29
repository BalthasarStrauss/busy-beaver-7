(* SBC7_3925.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3925) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3925_00 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD1RG_0RB---_0LA0RF_0RC1LD_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3925_01 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD1RG_1RB---_0LA0RB_0RC1LD_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_3925_02 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD---_1LB0LE_1RA0RG_1RD0LA_1RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3925_03 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD0LG_1LB1RF_1RA---_0LG1LC_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD0RG_1RB1LF_1LA---_0RG1RC_0RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3925_04 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD0RA_1LB0RC_0RA---_1LG1LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD0LA_1RB0LC_0LA---_1RG1RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3925_05 : ~halts (TM_from_str "1RB0LF_0RC1LF_0LD1RA_1RE0LA_1LD---_1RE0RG_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3925_06 : ~halts (TM_from_str "1RB0LF_0RC1LF_0RD0LA_1LE0LA_1RB---_1RC0LG_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RF_0LD0RA_1RE0RA_1LB---_1LC0RG_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3925_07 : ~halts (TM_from_str "1RB0LF_0RC1LF_0RD0LA_1LE0LE_1RB---_1RC0LG_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RF_0LD0RA_1RE0RE_1LB---_1LC0RG_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3925_08 : ~halts (TM_from_str "1RB0LF_0RC1LF_0RD0LA_1LE1LB_1RB---_1RC0LG_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RF_0LD0RA_1RE1RB_1LB---_1LC0RG_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3925_09 : ~halts (TM_from_str "1RB0LF_0RC1LF_1LD0RD_0LE1RB_1RB1LC_0LG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RF_1RD0LD_0RE1LB_1LB1RC_0RG0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3925_10 : ~halts (TM_from_str "1RB0LF_0RC1LF_1LD1RA_0LE1LB_1RB1LD_---0RG_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3925_11 : ~halts (TM_from_str "1RB0LF_0RC1LF_1LD1RA_0LE1RA_1RB1LD_---0RG_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3925_12 : ~halts (TM_from_str "1RB0LF_0RC1LF_1LD1RA_0LE1RA_1RB1RC_---0RG_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3925_13 : ~halts (TM_from_str "1RB0LF_0RC1LF_1LD1RB_0LE0RA_1RB1LC_0LD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RF_1RD1LB_0RE0LA_1LB1RC_0RD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3925_14 : ~halts (TM_from_str "1RB0LF_0RC1LF_1LD1RB_0LE0RA_1RB1LC_0LG0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RF_1RD1LB_0RE0LA_1LB1RC_0RG0LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
