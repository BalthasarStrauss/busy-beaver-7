(* SBC7_1213.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1213) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_1213_00 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LB---_1LF0RC_1LA1RE_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RB---_1RF0LC_1RA1LE_0LA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_1213_01 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LB---_1LF0RC_1LA1RE_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RB---_1RF0LC_1RA1LE_0LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_1213_02 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LB---_1LF0RC_1RB1LA_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RB---_1RF0LC_1LB1RA_0LA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_1213_03 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LB---_1LF1LB_1LA0RB_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RB---_1RF1RB_1RA0LB_0LA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_1213_04 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LB---_1LF1LB_1LA0RB_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RB---_1RF1RB_1RA0LB_0LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_1213_05 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LB---_1LF1LB_1LA0RG_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RB---_1RF1RB_1RA0LG_0LA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_1213_06 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LB---_1LF1LB_1LA0RG_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RB---_1RF1RB_1RA0LG_0LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_1213_07 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LB---_1LF1LB_1LA0RG_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RB---_1RF1RB_1RA0LG_0LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_1213_08 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LB---_1LF1LB_1LA1LA_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RB---_1RF1RB_1RA1RA_0LA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_1213_09 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LB---_1LF1LB_1LA1LA_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RB---_1RF1RB_1RA1RA_0LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_1213_10 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LB---_1LF1LB_1LA1RE_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RB---_1RF1RB_1RA1LE_0LA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_1213_11 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LB---_1LF1LB_1RB1LA_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RB---_1RF1RB_1LB1RA_0LA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=101110 d1a=- *)
Lemma sbc7_1213_12 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LE---_0LF0RB_1LA0RC_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RE---_0RF0LB_1RA0LC_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A C (@nil Sym) (@nil Sym) [1;0;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [1;0;0;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=101110 d1a=- *)
Lemma sbc7_1213_13 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LE---_0LF0RB_1LA0RD_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RE---_0RF0LB_1RA0LD_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A C (@nil Sym) (@nil Sym) [1;0;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [1;0;0;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=101110 d1a=- *)
Lemma sbc7_1213_14 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LE---_0LF0RG_1LA0RD_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RE---_0RF0LG_1RA0LD_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A C (@nil Sym) (@nil Sym) [1;0;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [1;0;0;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
