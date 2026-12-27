(* CTL7D_5008.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5008) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5008_00 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0RE_0RA1LE_0RG0LF_1RA0LE_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0LE_0LA1RE_0LG0RF_1LA0RE_0RA1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5008_01 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RF_1LE0LE_1RB0LD_1RG1RA_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LF_1RE0RE_1LB0RD_1LG1LA_1LE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5008_02 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_0LE1LD_1RA0LG_1LD0RD_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LB_0RE1RD_1LA0RG_1RD0LD_1RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5008_03 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_1RF0LE_0LD1LC_1LB1RB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LB_1LF0RE_0RD1RC_1RB1LB_0RA1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5008_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_1RF0LE_0LD1LC_1RA0RB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LB_1LF0RE_0RD1RC_1LA0LB_0RA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5008_05 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_---1LE_1RB0LF_1RA0LE_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_---1RE_1LB0RF_1LA0RE_0LA1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5008_06 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_1RC1LE_1RD0LF_1RA0LE_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_1LC1RE_1LD0RF_1LA0RE_0LA1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5008_07 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RC_1LE1LB_1LF0LE_0LG1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LC_1RE1RB_1RF0RE_0RG1RF_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5008_08 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0RG_1LE0RF_1LC0LE_1RB0RA_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1LD0LG_1RE0LF_1RC0RE_1LB0LA_0LE0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5008_09 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RA_0LE0RE_0LG0LF_0LG1LD_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD0LA_0RE0LE_0RG0RF_0RG1RD_1RA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5008_10 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RA_0LE0RE_0LG0LF_0LG1LD_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD0LA_0RE0LE_0RG0RF_0RG1RD_1RB0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5008_11 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0LF_1RE0RC_1LF1RG_1LC0LC_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1LD0RF_1LE0LC_1RF1LG_1RC0RC_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5008_12 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RA_1LE0LE_1RF0LD_1LB0RE_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LA_1RE0RE_1LF0RD_1RB0LE_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5008_13 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RA_1LE0LE_1RF0LD_1RC0RE_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LA_1RE0RE_1LF0RD_1LC0LE_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5008_14 : ~halts (TM_from_str "1RB0LA_0RC0RF_0RD1RA_1LE1RD_1LF0LA_0LE0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LF_0LD1LA_1RE1LD_1RF0RA_0RE0LG_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5008_15 : ~halts (TM_from_str "1RB0LA_0RC1RA_0RD1RA_1LE0RG_0LD0LF_1LB1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LA_0LD1LA_1RE0LG_0RD0RF_1RB1RB_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5008_16 : ~halts (TM_from_str "1RB0LA_0RC1RB_1RD0RG_1RE---_0LF1LF_1LA1LE_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_1LD0LG_1LE---_0RF1RF_1RA1RE_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5008_17 : ~halts (TM_from_str "1RB0LA_0RC1RD_1RD---_1RE1RF_1LF0RD_0RD0LG_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_1LD---_1LE1LF_1RF0LD_0LD0RG_0RE1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5008_18 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA1LC_1RB0RF_0RG---_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA1RC_1LB0LF_0LG---_1RC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5008_19 : ~halts (TM_from_str "1RB0LA_0RC1RG_1RD1LD_1LE1RB_0LE0RF_1LC1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LG_1LD1RD_1RE1LB_0RE0LF_1RC1LF_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5008_20 : ~halts (TM_from_str "1RB0LA_0RC1RG_1RD1LD_1LE1RB_1RC0RF_1LC1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LG_1LD1RD_1RE1LB_1LC0LF_1RC1LF_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5008_21 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LA0LB_1LB1RE_1LF1RG_---1LD_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1RA0RB_1RB1LE_1RF1LG_---1RD_0LF1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5008_22 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LA0LC_1LA1RE_1RF1RG_0LG0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1RA0RC_1RA1LE_1LF1LG_0RG0RD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5008_23 : ~halts (TM_from_str "1RB0LA_1LC1RA_1RD1LB_1RG0RE_0RF1RD_1LF1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_1LD1RB_1LG0LE_0LF1LD_1RF1LE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5008_24 : ~halts (TM_from_str "1RB0LA_1LC1RF_1LE1LD_0LB0RC_1LF0LG_1LA0RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1RE1RD_0RB0LC_1RF0RG_1RA0LF_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
