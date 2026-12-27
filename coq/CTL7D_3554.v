(* CTL7D_3554.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3554) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3554_00 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LA0LD_0LE0RB_1RA0LD_---1RE_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RA0RD_0RE0LB_1LA0RD_---1LE_0LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3554_01 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RB1LD_1LE---_1LA0LE_0RA0RG_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1LB1RD_1RE---_1RA0RE_0LA0LG_1LE1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3554_02 : ~halts (TM_from_str "1RB1LG_1LC1LA_1LA1RD_0RC1LE_---0LF_1RD0LD_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_1RA1LD_0LC1RE_---0RF_1LD0RD_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3554_03 : ~halts (TM_from_str "1RB1LG_1LC1LB_---0LD_1LE0LA_0RF1RF_1LA1RE_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RB_---0RD_1RE0RA_0LF1LF_1RA1LE_0RG1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3554_04 : ~halts (TM_from_str "1RB1LG_1LC1LE_0LA0LD_1RE0LC_0RF0LB_1LD0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RE_0RA0RD_1LE0RC_0LF0RB_1RD0LD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3554_05 : ~halts (TM_from_str "1RB1LG_1LC1LG_1LD1LC_1RE0RG_1RD0RF_---1RD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RG_1RD1RC_1LE0LG_1LD0LF_---1LD_1RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3554_06 : ~halts (TM_from_str "1RB1LG_1LC1RC_0RF1LD_1LE0LB_1LA1RE_---1RD_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LC_0LF1RD_1RE0RB_1RA1LE_---1LD_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3554_07 : ~halts (TM_from_str "1RB1LG_1LC1RC_1RD1LC_1RE0RB_0LF1LE_1RA0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LC_1LD1RC_1LE0LB_0RF1RE_1LA0RA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3554_08 : ~halts (TM_from_str "1RB1LG_1LC1RD_1RA1LD_0RB1LE_---0LF_1RD0LD_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_1LA1RD_0LB1RE_---0RF_1LD0RD_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3554_09 : ~halts (TM_from_str "1RB1LG_1LC1RD_1RE1LA_0RF0RC_0LC---_0LA0RG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_1LE1RA_0LF0LC_0RC---_0RA0LG_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3554_10 : ~halts (TM_from_str "1RB1LG_1LC1RE_0RF1LD_1LA0LC_0RB0RD_1RB0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0LF1RD_1RA0RC_0LB0LD_1LB0RB_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3554_11 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LA1LD_1RE0LC_0LF0RF_0LA0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RA1RD_1LE0RC_0RF0LF_0RA0LC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3554_12 : ~halts (TM_from_str "1RB1LG_1LC1RG_1RD1LB_0RF1RE_1RE0RF_1RA1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LG_1LD1RB_0LF1LE_1LE0LF_1LA1LD_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3554_13 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD1RD_1LA0RF_0RF1LF_0LA1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0LD1LD_1RA0LF_0LF1RF_0RA1RF_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3554_14 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD1RE_1LE0LE_0RF0LD_1LA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1RD1LE_1RE0RE_0LF0RD_1RA1LG_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3554_15 : ~halts (TM_from_str "1RB1LG_1RC1LE_1LD0RC_0LA1LE_1RE1LF_1LC0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RE_1RD0LC_0RA1RE_1LE1RF_1RC0RF_---0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3554_16 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD1RA_---1LE_1LA0LF_1RC1RC_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD1LA_---1RE_1RA0RF_1LC1LC_0RD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3554_17 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RE_1LA0LC_1RB1LC_1LC0LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD0LE_1RA0RC_1LB1RC_1RC0RC_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3554_18 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD1RE_1RF0RC_0RC1RD_---1LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD1LE_1LF0LC_0LC1LD_---1RG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3554_19 : ~halts (TM_from_str "1RB1RA_0LC1RE_1RB1LD_1LC0LC_0RF1RA_---1RG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_1LB1RD_1RC0RC_0LF1LA_---1LG_0LC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3554_20 : ~halts (TM_from_str "1RB1RA_0RC0LE_1RD0RA_0LE---_1RG1LF_1LG1LE_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RE_1LD0LA_0RE---_1LG1RF_1RG1RE_1RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3554_21 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD1LE_1LE0LE_1RF0LD_0RA0RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LG_1LD1RE_1RE0RE_1LF0RD_0LA0LD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3554_22 : ~halts (TM_from_str "1RB1RA_1LC0LB_1LE0RD_0LE1RC_1RF0LD_1RG---_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RB_1RE0LD_0RE1LC_1LF0RD_1LG---_1RA1RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3554_23 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0LF1RE_---0RF_0RC1RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0RF1LE_---0LF_0LC1LG_0LA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3554_24 : ~halts (TM_from_str "1RB1RA_1LC0RB_0RF1RD_1RC0LE_1LF1LD_1LG1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_0LF1LD_1LC0RE_1RF1RD_1RG1RE_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
