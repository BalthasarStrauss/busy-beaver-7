(* CTL7D_295.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 295) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_00 : ~halts (TM_from_str "1RB0LD_1RC1LE_0LA0RA_1RA1LA_1LG1LF_0LA0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_0RA0LA_1LA1RA_1RG1RF_0RA0RB_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_295_01 : ~halts (TM_from_str "1RB0LD_1RC1LE_0RD0RE_1LA1RF_0RG0LA_0LB---_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_0LD0LE_1RA1LF_0LG0RA_0RB---_0RD0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_02 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RE_---1LA_0RF0LA_1LG0RC_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LE_---1RA_0LF0RA_1RG0LC_0RF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_03 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RE_0RD1LA_1RF0LA_1LG0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LE_0LD1RA_1LF0RA_1RG0LC_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_04 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RE_1LG1LA_0RF0LA_0LB0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LE_1RG1RA_0LF0RA_0RB0LC_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_05 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RF_0LC1LD_---1LB_0LB1RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LF_0RC1RD_---1RB_0RB1LG_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_06 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LD0RE_---1LE_0RG1LF_0RD0LB_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RD0LE_---1RE_0LG1RF_0LD0RB_0RG0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_07 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LD1RF_1LE1LD_1LB0LA_---0RG_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RD1LF_1RE1RD_1RB0RA_---0LG_1RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_08 : ~halts (TM_from_str "1RB0LD_1RC1LE_1RD0RF_1LB1RG_0RA0LB_0RE---_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1LD0LF_1RB1LG_0LA0RB_0LE---_0LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_09 : ~halts (TM_from_str "1RB0LD_1RC1LF_0LD0RG_0LE1LD_1LA1RE_---1LB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_0RD0LG_0RE1RD_1RA1LE_---1RB_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_10 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0LF_1LE1RC_0RB0RF_1RE0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0RF_1RE1LC_0LB0LF_1LE0RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_11 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RG_0LE1LD_1LA1RC_---1LB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0LG_0RE1RD_1RA1LC_---1RB_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_12 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RG_0LE1LD_1LA1RE_---1LB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0LG_0RE1RD_1RA1LE_---1RB_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_13 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LD0RA_0LE1LE_0LG1LA_0LC0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RD0LA_0RE1RE_0RG1RA_0RC0RF_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_14 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LD0RA_0LE1LE_1LG1LA_0LC0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RD0LA_0RE1RE_1RG1RA_0RC0RF_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_15 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LD0RG_0LE1LD_1LA1RE_---1LB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RD0LG_0RE1RD_1RA1LE_---1RB_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_16 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD0RG_0LE1LD_1LA1RE_---1LB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1LD0LG_0RE1RD_1RA1LE_---1RB_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_17 : ~halts (TM_from_str "1RB0LD_1RC1LG_0LD0RE_0LE1LD_0RF1LB_0LA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_0RD0LE_0RE1RD_0LF1RB_0RA0RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_18 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0LG_1LF0RE_0LB---_0RB0RG_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0RG_1RF0LE_0RB---_0LB0LG_1LF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_19 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA1RD_1RF0LE_0LB1RG_0RA---_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA1LD_1LF0RE_0RB1LG_0LA---_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_20 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LD0LG_1RA0LE_0RG0LF_1LE0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_1RD0RG_1LA0RE_0LG0RF_1RE0RA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_21 : ~halts (TM_from_str "1RB0LD_1RC1LG_1RD0RD_0LE1RF_1LA0LA_1LE0RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_1LD0LD_0RE1LF_1RA0RA_1RE0LC_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_22 : ~halts (TM_from_str "1RB0LD_1RC1RA_0LA0RA_1LF1LE_1LC1LG_0RB0RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_0RA0LA_1RF1RE_1RC1RG_0LB0LD_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_23 : ~halts (TM_from_str "1RB0LD_1RC1RA_0LA0RA_1LF1LE_1LC1LG_0RB1LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_0RA0LA_1RF1RE_1RC1RG_0LB1RC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_24 : ~halts (TM_from_str "1RB0LD_1RC1RA_0LA0RA_1LG1LE_1RF1LF_---1LG_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_0RA0LA_1RG1RE_1LF1RF_---1RG_0LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
