(* CTL7D_5958.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5958) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_00 : ~halts (TM_from_str "1RB1LF_1LC1LE_0LA0RD_1LG1RE_1RC0RF_0LB0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RE_0RA0LD_1RG1LE_1LC0LF_0RB0RG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_01 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD1RB_1LE0RD_1LA---_1LA0LD_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_0LD1LB_1RE0LD_1RA---_1RA0RD_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_02 : ~halts (TM_from_str "1RB1LG_0LB1RC_0RD0RG_0RE0LF_1RF---_1LF1LA_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1LC_0LD0LG_0LE0RF_1LF---_1RF1RA_1RB0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_03 : ~halts (TM_from_str "1RB1LG_0LC0LC_---1LD_1RE0LC_1LG0RF_0RG1RF_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RC_---1RD_1LE0RC_1RG0LF_0LG1LF_1RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_04 : ~halts (TM_from_str "1RB1LG_0LC0LC_---1LD_1RE0LC_1RG0RF_0RG1RF_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RC_---1RD_1LE0RC_1LG0LF_0LG1LF_1RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_05 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RB_1LD1LE_0LA0LF_0RG0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD0LB_1RD1RE_0RA0RF_0LG0RD_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_06 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1RB_1LE0LA_0LC1LF_1RA0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1RD1LB_1RE0RA_0RC1RF_1LA0LC_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_07 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RA0LD_0RE0LF_0RC---_0LA0LF_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LA0RD_0LE0RF_0LC---_0RA0RF_1LE0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_08 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA0RD_1LF0LC_0RD1RE_1LD0RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA0LD_1RF0RC_0LD1LE_1RD0LE_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_09 : ~halts (TM_from_str "1RB1LG_1LC1RA_---0LD_1RD1LE_1LF0LC_1LA0RF_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_---0RD_1LD1RE_1RF0RC_1RA0LF_1RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_10 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RE0LD_0RA1LE_1LF0LC_1LA0RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_1LE0RD_0LA1RE_1RF0RC_1RA0LF_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_11 : ~halts (TM_from_str "1RB1LG_1LC1RD_0RA0LC_1LE0RD_0LA1LF_---0RB_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_0LA0RC_1RE0LD_0RA1RF_---0LB_0RD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_12 : ~halts (TM_from_str "1RB1LG_1RC---_1LD1RE_0RC0LD_1RF1LE_0LF1RA_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD1LE_0LC0RD_1LF1RE_0RF1LA_1LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_13 : ~halts (TM_from_str "1RB1RA_0LC1RE_0RE1LD_1LB0LF_0RA0LC_1LG0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_0LE1RD_1RB0RF_0LA0RC_1RG0RB_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_14 : ~halts (TM_from_str "1RB1RA_1LC0LD_1RD0RC_1LE0LA_1LF0LD_0LB0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_1LD0LC_1RE0RA_1RF0RD_0RB0RG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_15 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LE0LD_0LE0LF_1RA1RG_0LC0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RE0RD_0RE0RF_1LA1LG_0RC0LE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_16 : ~halts (TM_from_str "1RB1RA_1LC0RG_---1LD_1LE0LF_0RA0LD_0RD1LB_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_---1RD_1RE0RF_0LA0RD_0LD1RB_1RB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_17 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LF1LD_1RA0LE_---0RB_0LC1RG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1RF1RD_1LA0RE_---0LB_0RC1LG_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_18 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RA0LD_0RC1LE_1LG1LF_0LC0RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LA0RD_0LC1RE_1RG1RF_0RC0LC_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_19 : ~halts (TM_from_str "1RB1RA_1RC---_1LD1RD_1RA0LE_0RB0LF_0RF1LG_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC---_1RD1LD_1LA0RE_0LB0RF_0LF1RG_0LD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_20 : ~halts (TM_from_str "1RB1RA_1RC0LB_0RD1LC_1LE0RF_1LF---_1RE1LG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RB_0LD1RC_1RE0LF_1RF---_1LE1RG_0LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_21 : ~halts (TM_from_str "1RB1RA_1RC0LE_1LD0LG_0RE0LD_1RA0RF_1LE1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_1RD0RG_0LE0RD_1LA0LF_1RE1LD_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_22 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD0LE_---1LE_1RF1LF_0RB0LC_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_1RD0RE_---1RE_1LF1RF_0LB0RC_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_23 : ~halts (TM_from_str "1RB1RB_0LC0RE_1RA1LD_1LA1LC_1LG1RF_1RE0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC0LE_1LA1RD_1RA1RC_1RG1LF_1LE0RC_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5958_24 : ~halts (TM_from_str "1RB1RB_0RC1LB_1LD1RC_1LE1LF_---0RA_1RE1LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1RB_1RD1LC_1RE1RF_---0LA_1LE1RG_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
