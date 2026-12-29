(* SBC7_7085.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7085) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7085_00 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE1RD_0LF0LF_0LB1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE1LD_0RF0RF_0RB1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7085_01 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE1RD_1LF0LG_0RE1RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE1LD_1RF0RG_0LE1LC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7085_02 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE1RD_1LF0LG_0RF1RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE1LD_1RF0RG_0LF1LC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7085_03 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE1RD_1RC0LF_0LB1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE1LD_1LC0RF_0RB1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7085_04 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE1RD_1RC1LF_0RF0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE1LD_1LC1RF_0LF0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7085_05 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE1RE_1LF1LF_0RD0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE1LE_1RF1RF_0LD0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7085_06 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE1RE_1LF1RC_0RE0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE1LE_1RF1LC_0LE0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7085_07 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE1RE_1LF1RC_0RF0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE1LE_1RF1LC_0LF0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7085_08 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1RE1LF_0LE1LD_0RF0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1LE1RF_0RE1RD_0LF0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7085_09 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA1LD_0RD0LE_1LF---_0LG0LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA1RD_0LD0RE_1RF---_0RG0RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7085_10 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA1LD_0RD0LE_1LF---_0LG0LG_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA1RD_0LD0RE_1RF---_0RG0RG_0RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7085_11 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA1LD_0RD0LE_1LF---_1RF0LG_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA1RD_0LD0RE_1RF---_1LF0RG_0RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7085_12 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA1LD_0RE---_1LF0LE_0LG0LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA1RD_0LE---_1RF0RE_0RG0RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7085_13 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA1LD_0RE---_1LF0LE_0LG0LG_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA1RD_0LE---_1RF0RE_0RG0RG_0RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7085_14 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA1LD_0RE---_1LF0LE_1RF0LG_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA1RD_0LE---_1RF0RE_1LF0RG_0RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
