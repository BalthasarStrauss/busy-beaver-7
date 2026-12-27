(* CTL7D_5295.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5295) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5295_00 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0LE_1RF1LE_0LC1RC_---0RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0RE_1LF1RE_0RC1LC_---0LG_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5295_01 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LD0RG_1LA1LF_0RF1RC_0LA1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1RD0LG_1RA1RF_0LF1LC_0RA1RC_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5295_02 : ~halts (TM_from_str "1RB0LD_0RC1RA_1LC0RA_1LA1LE_1RC0LF_1LG0RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LA_1RC0LA_1RA1RE_1LC0RF_1RG0LF_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5295_03 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA0LA_1LE0RF_1LD1RB_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD---_1RA0RA_1RE0LF_1RD1LB_------") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5295_04 : ~halts (TM_from_str "1RB0LD_1LC---_1RF0RA_0RE0LG_1RF1LF_1LG1RC_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1LF0LA_0LE0RG_1LF1RF_1RG1LC_0RD1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5295_05 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RB_0RG1RE_1LF1LE_---0LG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LB_0LG1LE_1RF1RE_---0RG_1RD0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5295_06 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LC_0LC1LC_1RF1RB_1LB1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RC_0RC1RC_1LF1LB_1RB1LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5295_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0LF_1LC0LE_1LA0LD_1RA1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0RF_1RC0RE_1RA0RD_1LA1LG_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5295_08 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RA_0LF0LE_0LB0LF_1LG0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1LA_0RF0RE_0RB0RF_1RG0LE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5295_09 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RA_1LF0LE_0LB1LA_0RC1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1LA_1RF0RE_0RB1RA_0LC1LE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5295_10 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA1RC_1LF0RE_1RD1RC_0LA0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA1LC_1RF0LE_1LD1LC_0RA0RB_0RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5295_11 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0RA_1LF0LE_0RD1RE_0LA0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0LA_1RF0RE_0LD1LE_0RA0RF_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5295_12 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD---_1LB1RG_0LG0LF_1LC0LB_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD---_1RB1LG_0RG0RF_1RC0RB_0LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5295_13 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD0LE_1RE0RF_1LC1LE_0RA1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LC_1LD0RE_1LE0LF_1RC1RE_0LA1LG_---0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5295_14 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LD0LF_0LC0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RD0RF_0RC0LG_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5295_15 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LD0LC_1RE0LG_0RF0RD_1RA0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RD0RC_1LE0RG_0LF0LD_1LA0RC_1RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5295_16 : ~halts (TM_from_str "1RB0LE_1LC1LD_1LE0RB_0RE---_0RF0LB_1RC1RG_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RD_1RE0LB_0LE---_0LF0RB_1LC1LG_1RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5295_17 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD1RG_1LF0LA_0LD0LB_1RA0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1RD1LG_1RF0RA_0RD0RB_1LA0LA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5295_18 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD1RA_1LA1RD_0LD0LF_0LB0RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0RD1LA_1RA1LD_0RD0RF_0RB0LC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5295_19 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1RA_0RC0LE_1LD0LF_0LB1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD1LA_0LC0RE_1RD0RF_0RB1RA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5295_20 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD0RF_0RF1LA_0LD0LA_1RB1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RG_1RD0LF_0LF1RA_0RD0RA_1LB1LD_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5295_21 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD---_1LE0RB_0LF1LD_0LA0RD_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD---_1RE0LB_0RF1RD_0RA0LD_------") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5295_22 : ~halts (TM_from_str "1RB0LF_0LC---_1RE0LD_0LC1LD_0RF0RA_1LC0RG_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_1LE0RD_0RC1RD_0LF0LA_1RC0LG_1LF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5295_23 : ~halts (TM_from_str "1RB0LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_---0RD_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_---0LD_------") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5295_24 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1RD_1RB---_1RF1RB_1LA0LG_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1LD_1LB---_1LF1LB_1RA0RG_0RF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
