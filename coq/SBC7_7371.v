(* SBC7_7371.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7371) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7371_00 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LB_1RE1LD_0RB1RF_0RG0RE_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7371_01 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LB_1RE1LD_0RB1RF_0RG0RE_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7371_02 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LB_1RE1LD_1LC1RF_0RG0RE_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7371_03 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LB_1RE1LD_1RB1RF_0RG0RE_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7371_04 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LB_1RE1LD_1RB1RF_0RG0RE_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7371_05 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LB_1RE1LD_1RB1RF_0RG0RE_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7371_06 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LB_1RE1LD_1RB1RF_0RG0RE_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7371_07 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LB_1RE1LD_1RB1RF_0RG0RE_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7371_08 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LB_1RF0RE_0RC0LG_1LG1RF_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LD0RB_1LF0LE_0LC0RG_1RG1LF_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7371_09 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LB_1RF0RE_0RC0LG_1LG1RF_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LD0RB_1LF0LE_0LC0RG_1RG1LF_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7371_10 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LB_1RF0RE_0RC0LG_1LG1RF_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LD0RB_1LF0LE_0LC0RG_1RG1LF_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7371_11 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LB_1RF0RE_0RC0LG_1LG1RF_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LD0RB_1LF0LE_0LC0RG_1RG1LF_1RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7371_12 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LB_1RF0RE_0RC0LG_1LG1RF_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LD0RB_1LF0LE_0LC0RG_1RG1LF_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7371_13 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LB_1RF0RE_0RC0LG_1LG1RF_1RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LD0RB_1LF0LE_0LC0RG_1RG1LF_1LG1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7371_14 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LE_1RF1LC_1LD0LB_0RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LD0RE_1LF1RC_1RD0RB_0LG0LF_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
