(* CTL7D_144.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 144) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_00 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_0LD0LA_1RG0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_0RD0RA_1LG0LA_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_01 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_0LD0LA_1RG0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_0RD0RA_1LG0LA_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_02 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_0LD0LA_1RG0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_0RD0RA_1LG0LA_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_03 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_0LD0LA_1RG0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_0RD0RA_1LG0LA_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_04 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_0LD0LA_1RG0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_0RD0RA_1LG0LA_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_05 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_0LD0LA_1RG0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_0RD0RA_1LG0LA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_06 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_0LD0LA_1RG0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_0RD0RA_1LG0LA_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_07 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_0LD0LA_1RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_0RD0RA_1LG0LA_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_08 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_0LD0LA_1RG0RA_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_0RD0RA_1LG0LA_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_09 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_1LE0LA_0LG0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_1RE0RA_0RG0LA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_10 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_1LE0LA_0LG0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_1RE0RA_0RG0LA_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_11 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_1LE0LA_0LG0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_1RE0RA_0RG0LA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_12 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_1LE0LA_0LG0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_1RE0RA_0RG0LA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_13 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_1LE0LA_0LG0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_1RE0RA_0RG0LA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_14 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_1LE0LA_0LG0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_1RE0RA_0RG0LA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_15 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_1LE0LA_0LG0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_1RE0RA_0RG0LA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_16 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_1LE0LA_0LG0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_1RE0RA_0RG0LA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_17 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_1LE0LA_0LG0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_1RE0RA_0RG0LA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_18 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_1LE0LA_0LG0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_1RE0RA_0RG0LA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_19 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_1LE0LA_0LG0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_1RE0RA_0RG0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_20 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_1LE0LA_0LG0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_1RE0RA_0RG0LA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_21 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_1LE0LA_0LG0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_1RE0RA_0RG0LA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_22 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_1LE0LA_0LG0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_1RE0RA_0RG0LA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_23 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_1LE0LA_0LG0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_1RE0RA_0RG0LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_24 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_1LE0LA_0LG0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LF_1RE1LD_1RE0RA_0RG0LA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
