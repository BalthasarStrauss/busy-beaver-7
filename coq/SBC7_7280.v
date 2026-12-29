(* SBC7_7280.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7280) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_7280_00 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD1RE_0LA---_1RF1RD_0RC0RF_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_7280_01 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD1RE_0LA0LB_1RF0LG_1RC0RB_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_7280_02 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD1RE_0LA0LE_1RF0LG_1RC0RB_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_7280_03 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD1RE_0LA0RG_1RF---_0LD0RB_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_7280_04 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD0LA_1RE0RB_1RF0LA_0LC0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_7280_05 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD0LA_1RE0RB_1RF0LA_0LC1RF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_7280_06 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD0LA_1RE0RB_1RF0LA_0LE0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_7280_07 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD0LA_1RE0RB_1RF0LA_0LE0RF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_7280_08 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD0LA_1RE0RB_1RF0LA_0LE1RF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_7280_09 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD0LA_1RE0RB_1RF0LA_0LF0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7280_10 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD0LF_1LE0RA_0RF1LF_0LD0LA_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_1LD0RF_1RE0LA_0LF1RF_0RD0RA_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_7280_11 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD0RF_0LE1LD_0RF1LC_0LA1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_1LD0LF_0RE1RD_0LF1RC_0RA1LF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_7280_12 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD0RF_0LE1LD_1RB1LC_0LA1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_1LD0LF_0RE1RD_1LB1RC_0RA1LF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_7280_13 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD0RF_1RE0RB_1RF0LA_0LE0RF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_7280_14 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD0RF_1RE0RB_1RF0LA_0LE1RF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
