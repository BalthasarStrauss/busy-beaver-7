(* SBC7_11603.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11603) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11603_00 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RE_0LA1RG_0LF1LB_0RD1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LE_0RA1LG_0RF1RB_0LD1RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11603_01 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RE_0LA1RG_0LF1LB_1RB1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LE_0RA1LG_0RF1RB_1LB1RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11603_02 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RE_0LA1RG_0LF1RB_0RD1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LE_0RA1LG_0RF1LB_0LD1RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11603_03 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RE_0LA1RG_0LF1RB_1RB1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LE_0RA1LG_0RF1LB_1LB1RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11603_04 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RF_0LA1RG_0LE1LC_0LA0RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LF_0RA1LG_0RE1RC_0RA0LF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11603_05 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RF_0LA1RG_0LE1LC_0LA1LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LF_0RA1LG_0RE1RC_0RA1RB_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11603_06 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RF_0LA1RG_0LE1LC_0LA1RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LF_0RA1LG_0RE1RC_0RA1LB_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11603_07 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RG_0LA---_0LE1LF_0LB0RC_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LG_0RA---_0RE1RF_0RB0LC_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11603_08 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RG_0LA---_0LE1LF_0LB0RC_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LG_0RA---_0RE1RF_0RB0LC_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11603_09 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RG_0LA---_0LE1LF_0LB0RG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LG_0RA---_0RE1RF_0RB0LG_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11603_10 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RG_0LA---_0LE1LF_0LB0RG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LG_0RA---_0RE1RF_0RB0LG_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11603_11 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RG_0LA---_0LE1LF_0LB1LB_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LG_0RA---_0RE1RF_0RB1RB_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11603_12 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RG_0LA---_0LE1LF_0LB1LB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LG_0RA---_0RE1RF_0RB1RB_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11603_13 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RG_0LA---_0LE1LF_0LB1LB_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LG_0RA---_0RE1RF_0RB1RB_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11603_14 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RG_0LA---_0LE1LF_0LB1LD_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LG_0RA---_0RE1RF_0RB1RD_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
