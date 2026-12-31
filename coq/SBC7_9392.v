(* SBC7_9392.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9392) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9392_00 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD1RA_1RE1RE_0LA0RF_---0LD_0RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9392_01 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD1RA_1RE1RE_0LA1RF_---0LA_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9392_02 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD1RA_1RE1RE_0LA1RF_---0LA_0RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9392_03 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD1RA_1RE1RE_0LA1RF_---0LD_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9392_04 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD1RA_1RE1RE_0LA1RF_---0LD_0RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_9392_05 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD1RB_0LA---_1LF0LF_0RB1LD_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1LD1LB_0RA---_1RF0RF_0LB1RD_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_9392_06 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD1RB_0LA0LF_1LD1LB_0LA1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1LD1LB_0RA0RF_1RD1RB_0RA1RF_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9392_07 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD1RF_0LA---_0LA1LD_0RG0LA_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9392_08 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD1RF_0LA---_0LA1LE_0RG0LA_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9392_09 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD1RF_0LA---_0LA1LE_0RG0LE_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9392_10 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD1RF_0LA---_0RE1LD_0RG0LA_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_9392_11 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD1RF_0LA0RA_1LD0LB_0RC0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1LD1LF_0RA0LA_1RD0RB_0LC0RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_9392_12 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD1RF_0LA0RA_1LD0LB_1RF0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1LD1LF_0RA0LA_1RD0RB_1LF0RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_9392_13 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD1RF_0LA0RA_1LD1LB_1RF0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1LD1LF_0RA0LA_1RD1RB_1LF0RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9392_14 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD1RF_0LE---_0LA1LE_0RG0LA_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
