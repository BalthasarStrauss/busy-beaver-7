(* SBC7_9054.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9054) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9054_00 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1RB_1LD1LG_0RB0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA1LB_1RD1RG_0LB0RD_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9054_01 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1RB_1LF0RC_0LA1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA1LB_1RF0LC_0RA1LG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9054_02 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1RF_0LF1LG_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA1LF_0RF1RG_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9054_03 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA---_1LF0RG_0LB0LB_0RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA---_1RF0LG_0RB0RB_0LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9054_04 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA---_1LF0RG_0LB0LG_0RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA---_1RF0LG_0RB0RG_0LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9054_05 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA---_1LF0RG_0LB1LD_0RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA---_1RF0LG_0RB1RD_0LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9054_06 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA---_1LF0RG_0LB1LD_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA---_1RF0LG_0RB1RD_0LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9054_07 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA---_1LF0RG_0LB1LD_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA---_1RF0LG_0RB1RD_0LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_9054_08 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA---_1LF1LA_0LB0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA---_1RF1RA_0RB0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_9054_09 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA---_1LF1LA_0LG0RA_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA---_1RF1RA_0RG0LA_0LC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_9054_10 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA---_1LF1LG_0LB0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA---_1RF1RG_0RB0LA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_9054_11 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA---_1LF1LG_0LB0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA---_1RF1RG_0RB0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_9054_12 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA---_1LF1LG_0LB0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA---_1RF1RG_0RB0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_9054_13 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA---_1LF1RB_0LB0LG_0RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA---_1RF1LB_0RB0RG_0LG1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9054_14 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA---_1RB0RA_0LD1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA---_1LB0LA_0RD1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.
