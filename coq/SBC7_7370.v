(* SBC7_7370.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7370) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7370_00 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LA_0RB1LE_1RF1LE_1RC1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7370_01 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LA_0RE1LD_1RA1LF_1RG0RG_1RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7370_02 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LA_1RB1LE_1RF1LE_1RC1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7370_03 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LA_1RE1LD_0RG1RF_1RE0RE_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7370_04 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LA_1RE1LD_1RA1RF_1RG0RG_1RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7370_05 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LA_1RE1LD_1RG1RF_1RE0RE_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7370_06 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LB_1LF0RE_0RC0LG_1LG1RF_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LD0RB_1RF0LE_0LC0RG_1RG1LF_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7370_07 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LB_1LF0RE_0RC0LG_1LG1RF_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LD0RB_1RF0LE_0LC0RG_1RG1LF_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7370_08 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LB_1LF0RE_0RC0LG_1LG1RF_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LD0RB_1RF0LE_0LC0RG_1RG1LF_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7370_09 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LB_1LF0RE_0RC0LG_1LG1RF_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LD0RB_1RF0LE_0LC0RG_1RG1LF_1RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7370_10 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LB_1LF0RE_0RC0LG_1LG1RF_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LD0RB_1RF0LE_0LC0RG_1RG1LF_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7370_11 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LB_1LF0RE_0RC0LG_1LG1RF_1RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LD0RB_1RF0LE_0LC0RG_1RG1LF_1LG1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7370_12 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LB_1RE1LD_0RB1RF_0RG0RE_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7370_13 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LB_1RE1LD_0RB1RF_0RG0RE_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7370_14 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LB_1RE1LD_0RB1RF_0RG0RE_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
