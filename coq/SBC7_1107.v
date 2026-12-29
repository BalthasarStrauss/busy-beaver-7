(* SBC7_1107.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1107) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1107_00 : ~halts (TM_from_str "1RB0LA_0LC0RF_0RD0RB_0LE---_1LA0RG_1RE1LC_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_1107_01 : ~halts (TM_from_str "1RB0LA_0LC0RF_0RD1LB_1RE0RB_1LA1RC_1RG0LE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_1107_02 : ~halts (TM_from_str "1RB0LA_0LC0RF_0RD1LB_1RE0RB_1LA1RC_1RG0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_1107_03 : ~halts (TM_from_str "1RB0LA_0LC0RF_0RD1LB_1RE0RG_1LA1RC_1RC0LE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1107_04 : ~halts (TM_from_str "1RB0LA_0LC0RF_0RE0RD_0LE---_1LA0RF_1RG0LE_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1107_05 : ~halts (TM_from_str "1RB0LA_0LC0RF_0RE1RD_1LE---_1LA0RF_1RG0LE_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1107_06 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LC0RD_0LE1LF_1LA0RG_1RE---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1107_07 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LD1RC_1LA0RE_1RF0LD_1RD1LG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1107_08 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LE1LD_1LB0LF_0RB---_1RG1RB_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1RE1RD_1RB0RF_0LB---_1LG1LB_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1107_09 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LE1LD_1LB0LF_1LA---_1RG1RB_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1RE1RD_1RB0RF_1RA---_1LG1LB_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_1107_10 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LE1LD_1LB0LF_1LA---_1RG1RB_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1RE1RD_1RB0RF_1RA---_1LG1LB_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_1107_11 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LE1LD_1LB0LF_1LA0LG_1RE1RB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1RE1RD_1RB0RF_1RA0RG_1LE1LB_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_1107_12 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LE1LD_1LB0LF_1LA1LG_1RE1RB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1RE1RD_1RB0RF_1RA1RG_1LE1LB_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1107_13 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LE1LD_1LB0LF_1LF---_1RG1RB_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1RE1RD_1RB0RF_1RF---_1LG1LB_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1107_14 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LE1LD_1LB0LF_1RB---_1RG1RB_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1RE1RD_1RB0RF_1LB---_1LG1LB_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
