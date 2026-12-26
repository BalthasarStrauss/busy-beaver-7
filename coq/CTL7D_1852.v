(* CTL7D_1852.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1852) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_00 : ~halts (TM_from_str "1RB1RF_1LC1LA_1LA1RD_0RC1LE_---0RF_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1RA1LD_0LC1RE_---0LF_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_01 : ~halts (TM_from_str "1RB1RF_1LC1LA_1LD0LB_0RD1RE_1LF1RD_---0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1RD0RB_0LD1LE_1RF1LD_---0LG_1RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_02 : ~halts (TM_from_str "1RB1RF_1LC1LA_1LD0LB_1LE---_0RF1LF_1LB0RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1RD0RB_1RE---_0LF1RF_1RB0LG_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_03 : ~halts (TM_from_str "1RB1RF_1LC1LA_1LD0LB_1LE1RE_0RA1LA_---0RG_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1RD0RB_1RE1LE_0LA1RA_---0LG_1RB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_04 : ~halts (TM_from_str "1RB1RF_1LC1LA_1LD0LB_1RE1RA_---1LF_1LB0RG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1RD0RB_1LE1LA_---1RF_1RB0LG_0LE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_05 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RA1RD_---1LE_1LE0LB_1LB0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1LA1LD_---1RE_1RE0RB_1RB0LG_0LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_06 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RA1RD_---1LE_1LE0LB_1LF0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1LA1LD_---1RE_1RE0RB_1RF0LG_0LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_07 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD0LB_---1LE_1LB1RA_1LB0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1LD0RB_---1RE_1RB1LA_1RB0LG_0LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_08 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD0LB_---1LE_1LB1RA_1LF0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1LD0RB_---1RE_1RB1LA_1RF0LG_0LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_09 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD0LB_---1LE_1LB1RE_0LE0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1LD0RB_---1RE_1RB1LE_0RE0LG_0LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_10 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD0LB_---1LE_1LB1RE_1LB0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1LD0RB_---1RE_1RB1LE_1RB0LG_0LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_11 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD0LB_0RE1RD_1LF1RE_---0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1LD0RB_0LE1LD_1RF1LE_---0LG_1RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_12 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD0LB_1LF1RE_0RE1RD_---0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1LD0RB_1RF1LE_0LE1LD_---0LG_1RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_13 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD0LB_1RE0RD_0RG1RA_1LB0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1LD0RB_1LE0LD_0LG1LA_1RB0LE_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_14 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD0LB_1RE1RD_0RG1RA_1LB0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1LD0RB_1LE1LD_0LG1LA_1RB0LE_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_15 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD1LB_1RA0RE_0LA1RD_0RG0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1LD1RB_1LA0LE_0RA1LD_0LG0RC_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_16 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD1LB_1RA0RE_0LA1RD_1RG0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1LD1RB_1LA0LE_0RA1LD_1LG0RC_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_17 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LD0LC_0RE0RF_1RF---_0RG1RA_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0RD0RC_0LE0LF_1LF---_0LG1LA_1RA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_18 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LD0LC_1RE1LA_1RE0RA_---1RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0RD0RC_1LE1RA_1LE0LA_---1LG_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_19 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LD0RB_1RE0LD_0RA---_0RG0LC_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0RD0LB_1LE0RD_0LA---_0LG0RC_1LD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_20 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LD0RB_1RE0LD_0RA---_0RG0LG_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0RD0LB_1LE0RD_0LA---_0LG0RG_1LD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_21 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LD0RB_1RE0LD_0RA---_0RG1LD_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0RD0LB_1LE0RD_0LA---_0LG1RD_1LD1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_22 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LD1LC_1RE0LD_0RA---_0RG1LD_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0RD1RC_1LE0RD_0LA---_0LG1RD_1LD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_23 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LD1LC_1RE0LD_0RA---_0RG1LD_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0RD1RC_1LE0RD_0LA---_0LG1RD_1LD1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1852_24 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LE0LD_1RA0LC_1RE0RA_1RG0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0RE0RD_1LA0RC_1LE0LA_1LG0RB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
