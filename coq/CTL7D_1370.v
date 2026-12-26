(* CTL7D_1370.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1370) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_00 : ~halts (TM_from_str "1RB1RA_1RC0RF_1RD0LE_1LE---_0LC1LF_1RG1LE_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1LD0RE_1RE---_0RC1RF_1LG1RE_0LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_01 : ~halts (TM_from_str "1RB1RA_1RC0RF_1RD0LE_1LE0LC_1RG0LB_1LD1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1LD0RE_1RE0RC_1LG0RB_1RD1LF_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_02 : ~halts (TM_from_str "1RB1RA_1RC0RF_1RD0LE_1LE0LC_1RG0LB_1LD1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1LD0RE_1RE0RC_1LG0RB_1RD1LF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_03 : ~halts (TM_from_str "1RB1RA_1RC0RF_1RD0LG_1LE0LC_1RA0LB_1LD1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1LD0RG_1RE0RC_1LA0RB_1RD1LF_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_04 : ~halts (TM_from_str "1RB1RA_1RC0RF_1RD0RG_1LE0LC_1LF0LF_1RA0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1LD0LG_1RE0RC_1RF0RF_1LA0RD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_05 : ~halts (TM_from_str "1RB1RA_1RC0RF_1RD1LG_0LE0RA_0LF1LE_1LB1LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1LD1RG_0RE0LA_0RF1RE_1RB1RE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_06 : ~halts (TM_from_str "1RB1RA_1RC0RF_1RD1LG_1RE0RA_0LF1LE_1LB1LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1LD1RG_1LE0LA_0RF1RE_1RB1RE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_07 : ~halts (TM_from_str "1RB1RA_1RC0RG_0LD0RF_1LE0RC_1LF0LD_1RA0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_0RD0LF_1RE0LC_1RF0RD_1LA0RE_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_08 : ~halts (TM_from_str "1RB1RA_1RC0RG_0RD---_1LE0LG_0LF0LE_1RC1LG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_0LD---_1RE0RG_0RF0RE_1LC1RG_0LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_09 : ~halts (TM_from_str "1RB1RA_1RC0RG_0RD---_1LE1RB_0LF0LE_1RC1LG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_0LD---_1RE1LB_0RF0RE_1LC1RG_0LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_10 : ~halts (TM_from_str "1RB1RA_1RC0RG_0RD---_1RE0RE_0LF0LE_1LG1LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_0LD---_1LE0LE_0RF0RE_1RG1RF_0LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_11 : ~halts (TM_from_str "1RB1RA_1RC0RG_0RD0LE_1RE1RA_0LF0LE_1LC1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_0LD0RE_1LE1LA_0RF0RE_1RC1RF_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_12 : ~halts (TM_from_str "1RB1RA_1RC0RG_0RD0LG_1RE1RA_0LF0LE_1LC1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_0LD0RG_1LE1LA_0RF0RE_1RC1RF_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_13 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD---_0LF1LE_0RC1LD_1LG1LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD---_0RF1RE_0LC1RD_1RG1RF_0LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_14 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0LB_1LF1LE_0LC0LE_0RB---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD0RB_1RF1RE_0RC0RE_0LB---_1LA0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_15 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0LC_1RB1LE_1LG0RF_---1LC_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD0RC_1LB1RE_1RG0LF_---1RC_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_16 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0LG_0RA0RE_1LF1RE_---1LC_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD0RG_0LA0LE_1RF1LE_---1RC_1LD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_17 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0RA_0LF0LE_1LC0LD_1RA1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD0LA_0RF0RE_1RC0RD_1LA1RF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_18 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD---_0LE1LD_0LG1LF_0LE0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1LD---_0RE1RD_0RG1RF_0RE0RF_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_19 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD0LC_1LE1LB_0RA1LF_1LE1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1LD0RC_1RE1RB_0LA1RF_1RE1RC_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_20 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD0LC_1LE1LB_0RA1LF_1RA1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1LD0RC_1RE1RB_0LA1RF_1LA1RC_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_21 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD1LC_1RE1LF_1LD---_1RA0LD_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1LD1RC_1LE1RF_1RD---_1LA0RD_1LF1LG") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_22 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD1RB_1LE1LD_---1LF_0LG1RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1LD1LB_1RE1RD_---1RF_0RG1LG_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_23 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LC0RD_1RE1RG_1LF---_0RG0LF_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RB_0RC0LD_1LE1LG_1RF---_0LG0RF_1RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1370_24 : ~halts (TM_from_str "1RB1RA_1RC1LB_0RD1RG_1RE1RA_0LF0LE_1LC1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RB_0LD1LG_1LE1LA_0RF0RE_1RC1RF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
