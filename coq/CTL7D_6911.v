(* CTL7D_6911.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6911) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6911_00 : ~halts (TM_from_str "1RB1LF_0RC1LF_0LD0RD_1LE0LF_1RB1LC_1LC0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RF_0RD0LD_1RE0RF_1LB1RC_1RC0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6911_01 : ~halts (TM_from_str "1RB1LF_0RC1LF_0LD0RD_1LE0LG_1RA1LC_0LE0RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RF_0RD0LD_1RE0RG_1LA1RC_0RE0LF_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6911_02 : ~halts (TM_from_str "1RB1LF_0RC1LG_0LD0RD_1LE0LF_1RA0RA_1LC0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RG_0RD0LD_1RE0RF_1LA0LA_1RC0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6911_03 : ~halts (TM_from_str "1RB1LF_0RC1LG_0LD0RD_1LE0LF_1RA1LC_1LC0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RG_0RD0LD_1RE0RF_1LA1RC_1RC0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6911_04 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD0LB_1LE1LG_1LA1LE_0LE1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD0RB_1RE1RG_1RA1RE_0RE1RD_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6911_05 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA1LD_1LE0RA_0RD1LG_0LB---_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA1RD_1RE0LA_0LD1RG_0RB---_1LD0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6911_06 : ~halts (TM_from_str "1RB1LF_1LC1RB_0RE0RD_1LA1RC_1LF1RG_0LA1LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_0LE0LD_1RA1LC_1RF1LG_0RA1RF_1LE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6911_07 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LE1LA_0RD0RB_0LG0LA_0LA0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0RE1RA_0LD0LB_0RG0RA_0RA0RF_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6911_08 : ~halts (TM_from_str "1RB1LF_1LC1RF_1LE1LD_1RC0LC_0RA0LE_1RG1RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_1RE1RD_1LC0RC_0LA0RE_1LG1LD_---0LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6911_09 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0LF_0LE0RE_1LA0LG_0RE0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD0RF_0RE0LE_1RA0RG_0LE0LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6911_10 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD0RA_0RB0LE_1LD0RF_1RD---_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD0LA_0LB0RE_1RD0LF_1LD---_1RB1RF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6911_11 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD1LA_1RE0LC_1LC0RE_0LE0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD1RA_1LE0RC_1RC0LE_0RE0LA_1LD---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6911_12 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LA_1LE1LD_0RA0LC_1RF1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RA_1RE1RD_0LA0RC_1LF1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6911_13 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LA_1LE1LD_1RF0LC_0LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RA_1RE1RD_1LF0RC_0RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6911_14 : ~halts (TM_from_str "1RB1LF_1RC1RG_0LD1LC_---1LE_1LG0LF_1RA0LE_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_0RD1RC_---1RE_1RG0RF_1LA0RE_0LB0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6911_15 : ~halts (TM_from_str "1RB1LG_0LB1RC_0LD1LC_0LF1RE_1LD0RE_0RF1LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1LC_0RD1RC_0RF1LE_1RD0LE_0LF1RA_0RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6911_16 : ~halts (TM_from_str "1RB1LG_0LC1RE_1RD1LC_0RF0LB_0RD1RE_1LF1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_1LD1RC_0LF0RB_0LD1LE_1RF1RA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6911_17 : ~halts (TM_from_str "1RB1LG_0RC0LA_0LD0RE_1LE1RB_1RD0RF_1RE1LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_0RD0LE_1RE1LB_1LD0LF_1LE1RD_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6911_18 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD---_1RE0RG_1LF0LA_1RE0LB_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD---_1LE0LG_1RF0RA_1LE0RB_0LE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6911_19 : ~halts (TM_from_str "1RB1LG_0RC0LG_0RD0LA_1LE0LB_1LF0RB_1LB---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RG_0LD0RA_1RE0RB_1RF0LB_1RB---_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6911_20 : ~halts (TM_from_str "1RB1LG_0RC1LG_0LD0RD_1LE0LG_0RF1LC_---1RA_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RG_0RD0LD_1RE0RG_0LF1RC_---1LA_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6911_21 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD1RG_1LE1RA_1LA0LC_---1RD_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD1LG_1RE1LA_1RA0RC_---1LD_0LD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6911_22 : ~halts (TM_from_str "1RB1LG_1LB0LC_0LD1LG_1RE---_0RE1RF_1LA0LB_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB0RC_0RD1RG_1LE---_0LE1LF_1RA0RB_1LB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6911_23 : ~halts (TM_from_str "1RB1LG_1LB0LC_1LD0RE_1RE0LD_1LF0RC_1RA0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB0RC_1RD0LE_1LE0RD_1RF0LC_1LA0RA_---0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6911_24 : ~halts (TM_from_str "1RB1LG_1LC0RA_0LD0LC_1LE1RF_0LF0LG_1LG---_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_0RD0RC_1RE1LF_0RF0RG_1RG---_0LB1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
