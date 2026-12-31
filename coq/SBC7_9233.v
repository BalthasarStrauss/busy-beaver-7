(* SBC7_9233.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9233) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9233_00 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RG_0LA---_0LF0RB_1LC0LD_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LG_0RA---_0RF0LB_1RC0RD_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9233_01 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RG_0LA---_0LF0RG_1LC0LD_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LG_0RA---_0RF0LG_1RC0RD_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9233_02 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RG_0LA---_0LF1LB_0RC0LD_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LG_0RA---_0RF1RB_0LC0RD_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9233_03 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RG_0LA---_0LF1LF_0RC0LD_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LG_0RA---_0RF1RF_0LC0RD_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9233_04 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RG_0LA---_0LF1LG_0RC0LD_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LG_0RA---_0RF1RG_0LC0RD_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9233_05 : ~halts (TM_from_str "1RB1LE_0RC0RE_1RD---_0LA0RG_1LF1RF_1LA0LD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1LD---_0RA0LG_1RF1LF_1RA0RD_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9233_06 : ~halts (TM_from_str "1RB1LE_0RC0RE_1RD---_1LA0LG_0RF0RA_1LD0LF_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1LD---_1RA0RG_0LF0LA_1RD0RF_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9233_07 : ~halts (TM_from_str "1RB1LE_0RC0RE_1RD---_1LA0RC_1RF0RA_1LA0LG_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1LD---_1RA0LC_1LF0LA_1RA0RG_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9233_08 : ~halts (TM_from_str "1RB1LE_0RC0RE_1RD0LD_0LA0RG_1LF1RF_1LA1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1LD0RD_0RA0LG_1RF1LF_1RA1RD_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9233_09 : ~halts (TM_from_str "1RB1LE_0RC0RE_1RD0LD_0LA1RA_1LF0RG_1LA1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1LD0RD_0RA1LA_1RF0LG_1RA1RD_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9233_10 : ~halts (TM_from_str "1RB1LE_0RC0RE_1RD0LF_1LA0LG_1RC0RA_---1LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1LD0RF_1RA0RG_1LC0LA_---1RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9233_11 : ~halts (TM_from_str "1RB1LE_0RC0RE_1RD0LF_1LA0LG_1RC0RA_---1LD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1LD0RF_1RA0RG_1LC0LA_---1RD_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_9233_12 : ~halts (TM_from_str "1RB1LE_0RC0RE_1RD1RB_0LA0LG_1LF0RC_1LA0LD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1LD1LB_0RA0RG_1RF0LC_1RA0RD_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_9233_13 : ~halts (TM_from_str "1RB1LE_0RC0RE_1RD1RE_0LA1LD_1LF0RG_1LA0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1LD1LE_0RA1RD_1RF0LG_1RA0RD_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_9233_14 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD---_1LA1RG_0LD0LB_1RD0RF_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.
