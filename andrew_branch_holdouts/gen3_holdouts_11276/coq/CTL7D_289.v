(* CTL7D_289.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 289) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_00 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_0RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_01 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_0RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_02 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_0LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_03 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_0LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_04 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_0LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_05 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_1RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_06 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_07 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_1LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_08 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LB0LD_1RA1LD_1RF0RB_0LG0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RB0RD_1LA1RD_1LF0LB_0RG0LA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_09 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LB0LD_1RA1LD_1RF0RB_0LG0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RB0RD_1LA1RD_1LF0LB_0RG0LA_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_10 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LB0LD_1RA1LD_1RF0RB_0LG0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RB0RD_1LA1RD_1LF0LB_0RG0LA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_11 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LB0LD_1RA1LD_1RF0RB_0LG0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RB0RD_1LA1RD_1LF0LB_0RG0LA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_12 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LB0LD_1RA1LD_1RF0RB_0LG0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RB0RD_1LA1RD_1LF0LB_0RG0LA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_13 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LB0LD_1RA1LD_1RF0RB_0LG0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RB0RD_1LA1RD_1LF0LB_0RG0LA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_14 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LB0LD_1RA1LD_1RF0RB_0LG0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RB0RD_1LA1RD_1LF0LB_0RG0LA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_15 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LB0LD_1RA1LD_1RF0RB_0LG0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RB0RD_1LA1RD_1LF0LB_0RG0LA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_16 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LB0LD_1RA1LD_1RF0RB_0LG0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RB0RD_1LA1RD_1LF0LB_0RG0LA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_17 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LB0LD_1RA1LD_1RF0RB_0LG0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RB0RD_1LA1RD_1LF0LB_0RG0LA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_18 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LB0LD_1RA1LD_1RF0RB_0LG0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RB0RD_1LA1RD_1LF0LB_0RG0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_19 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LB0LD_1RA1LD_1RF0RB_0LG0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RB0RD_1LA1RD_1LF0LB_0RG0LA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_20 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LB0LD_1RA1LD_1RF0RB_0LG0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RB0RD_1LA1RD_1LF0LB_0RG0LA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_21 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LB0LD_1RA1LD_1RF0RB_0LG0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RB0RD_1LA1RD_1LF0LB_0RG0LA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_22 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LB0LD_1RA1LD_1RF0RB_0LG0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RB0RD_1LA1RD_1LF0LB_0RG0LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_23 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LB0LD_1RA1LD_1RF0RB_0LG0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RB0RD_1LA1RD_1LF0LB_0RG0LA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_289_24 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LB0LD_1RA1LD_1RF0RB_0LG0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RB0RD_1LA1RD_1LF0LB_0RG0LA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
