(* CTL7D_687.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 687) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_687_00 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LD---_1LE0LE_0RG0LF_1RE0RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LD_1RD---_1RE0RE_0LG0RF_1LE0LG_1RC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_687_01 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LD---_1RG0LE_1RA0LF_1LE1RC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LD_1RD---_1LG0RE_1LA0RF_1RE1LC_1LA0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_687_02 : ~halts (TM_from_str "1RB0RE_1RC1RE_0RD1RA_1LA1LG_0LF0LG_---1LD_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LE_0LD1LA_1RA1RG_0RF0RG_---1RD_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_687_03 : ~halts (TM_from_str "1RB0RE_1RC1RE_0RD1RA_1LA1LG_0LF0LG_---1RD_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LE_0LD1LA_1RA1RG_0RF0RG_---1LD_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_687_04 : ~halts (TM_from_str "1RB0RE_1RC1RE_0RD1RA_1LA1LG_1LF0LG_---0RE_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LE_0LD1LA_1RA1RG_1RF0RG_---0LE_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_687_05 : ~halts (TM_from_str "1RB0RE_1RC1RE_0RD1RA_1LA1LG_1LF0LG_---1LC_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LE_0LD1LA_1RA1RG_1RF0RG_---1RC_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_687_06 : ~halts (TM_from_str "1RB0RE_1RC1RE_0RD1RG_1LA1LF_1LA0LF_1LD0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LE_0LD1LG_1RA1RF_1RA0RF_1RD0LA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_687_07 : ~halts (TM_from_str "1RB0RE_1RC1RE_1LD0LC_1RA0LE_1LF1RA_1LG1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LE_1RD0RC_1LA0RE_1RF1LA_1RG1LA_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_687_08 : ~halts (TM_from_str "1RB0RE_1RC1RE_1RD---_0LB1LG_1LF0RA_0LG1LD_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LE_1LD---_0RB1RG_1RF0LA_0RG1RD_1RF0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_687_09 : ~halts (TM_from_str "1RB0RE_1RC1RE_1RD---_0RE0RG_1LF1RA_0LG1LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LE_1LD---_0LE0LG_1RF1LA_0RG1RG_0RB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_687_10 : ~halts (TM_from_str "1RB0RE_1RC1RE_1RD---_1LE0RG_1LF1RA_0LG1LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LE_1LD---_1RE0LG_1RF1LA_0RG1RG_0RB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_687_11 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD---_1RE0LD_0RF1LD_0RG1RA_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LF_1RD---_1LE0RD_0LF1RD_0LG1LA_1RG1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_687_12 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD0LA_1LE0LE_1RF0LD_1RA0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LF_1RD0RA_1RE0RE_1LF0RD_1LA0RG_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_687_13 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD1LE_0RE0LC_1LC1RA_1LE0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LF_1RD1RE_0LE0RC_1RC1LA_1RE0LG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_687_14 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LD1LF_1LE1RD_1RA0LC_0LA0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LG_0RD1RF_1RE1LD_1LA0RC_0RA0LE_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_687_15 : ~halts (TM_from_str "1RB0RE_1RC1RG_0RD0LC_1LE1RA_1LF0LB_1RA0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LG_0LD0RC_1RE1LA_1RF0RB_1LA0RE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_687_16 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LD0LA_1LE0LE_1RF0LD_1RA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LG_1RD0RA_1RE0RE_1LF0RD_1LA0RF_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_687_17 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LD0LC_1RA1LC_1LF0RD_1LD0RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LG_1RD0RC_1LA1RC_1RF0LD_1RD0LF_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_687_18 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD---_1LE1LF_1RA0LD_1LD0LE_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LG_1LD---_1RE1RF_1LA0RD_1RD0RE_1LE0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_687_19 : ~halts (TM_from_str "1RB0RF_0LB0RC_0RD0LF_1LE1RA_1LF0RG_1LC0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB0LC_0LD0RF_1RE1LA_1RF0LG_1RC0RE_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_687_20 : ~halts (TM_from_str "1RB0RF_0LB0RC_1LD0RE_1LE1LA_1RA1RG_1RF0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB0LC_1RD0LE_1RE1RA_1LA1LG_1LF0RC_---1RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_687_21 : ~halts (TM_from_str "1RB0RF_0LB0RC_1LD0RG_1LE1LA_1RA0RF_1RF0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB0LC_1RD0LG_1RE1RA_1LA0LF_1LF0RC_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_687_22 : ~halts (TM_from_str "1RB0RF_0LB0RC_1LD0RG_1LE1LA_1RE1RD_1RF0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB0LC_1RD0LG_1RE1RA_1LE1LD_1LF0RC_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_687_23 : ~halts (TM_from_str "1RB0RF_0LB1RC_0RD1RG_1LE---_1LF0LF_1RC0LE_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1LC_0LD1LG_1RE---_1RF0RF_1LC0RE_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_687_24 : ~halts (TM_from_str "1RB0RF_0LB1RC_1LD1RG_0RF0LE_1LD1LF_1LE1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1LC_1RD1LG_0LF0RE_1RD1RF_1RE1LA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
