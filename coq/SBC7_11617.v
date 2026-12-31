(* SBC7_11617.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11617) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11617_00 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1LG1LG_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1RG1RG_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11617_01 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1LG1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1RG1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11617_02 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1LG1LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1RG1RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11617_03 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1LG1LG_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1RG1RG_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11617_04 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1LG1LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1RG1RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11617_05 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1LG1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1RG1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11617_06 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1RD1LG_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1LD1RG_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11617_07 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1RD1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1LD1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11617_08 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1RD1LG_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1LD1RG_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11617_09 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1RD1LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1LD1RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11617_10 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1RD1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1LD1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11617_11 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1RE1LG_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1LE1RG_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11617_12 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1RE1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1LE1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11617_13 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1RE1LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1LE1RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11617_14 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1RE1LG_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1LE1RG_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
