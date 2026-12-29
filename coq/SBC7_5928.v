(* SBC7_5928.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5928) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_5928_00 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RB1LD_1RB0LF_1LF0RC_1LG1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LB1RD_1LB0RF_1RF0LC_1RG1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5928_01 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE0LD_1LA---_0LB1LF_0LG0LB_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LE0RD_1RA---_0RB1RF_0RG0RB_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5928_02 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE0LD_1LA---_0LB1LF_0LG0LB_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LE0RD_1RA---_0RB1RF_0RG0RB_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5928_03 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE0LD_1LA---_0LB1LF_0LG0LG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LE0RD_1RA---_0RB1RF_0RG0RG_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5928_04 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE0LD_1LE0RC_1RB0LF_0LC1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LE0RD_1RE0LC_1LB0RF_0RC1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5928_05 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE0LD_1LE0RG_1RB0LF_0LC1LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LE0RD_1RE0LG_1LB0RF_0RC1RD_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5928_06 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RF0LD_1LA---_1LB1LF_0LG0RC_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LF0RD_1RA---_1RB1RF_0RG0LC_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5928_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RF0LD_1LA1LF_0LD1LB_1RB0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LF0RD_1RA1RF_0RD1RB_1LB0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5928_08 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RF1LD_0RE1RA_0RF0LB_0LB0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5928_09 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RF1LD_0RE1RA_0RF0LB_1LD0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5928_10 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RF1LD_0RE1RA_0RF0LE_0LB0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5928_11 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RG0LD_0RE---_0LF1LA_1LG0LD_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LG0RD_0LE---_0RF1RA_1RG0RD_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5928_12 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RG0LD_1LE---_1RB0LF_0LC0LC_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LG0RD_1RE---_1LB0RF_0RC0RC_1RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5928_13 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RG0LD_1LE---_1RB0LF_0LC0RA_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LG0RD_1RE---_1LB0RF_0RC0LA_1RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5928_14 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RG0LD_1LE---_1RB0LF_0LC0RA_1LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LG0RD_1RE---_1LB0RF_0RC0LA_1RG1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
