(* CTL7D_5113.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5113) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5113_00 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD0RA_0LF0LE_0LA1LD_1RB0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD0LA_0RF0RE_0RA1RD_1LB0RG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5113_01 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LA1LD_1RE0RB_0LF1LE_1LC0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1RA1RD_1LE0LB_0RF1RE_1RC0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5113_02 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD1RF_1LE0RA_0LA0LD_0RA1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD1LF_1RE0LA_0RA0RD_0LA1LA_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5113_03 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD0LF_1RE0LB_1LC0RE_1LA1LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD0RF_1LE0RB_1RC0LE_1RA1RB_0RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5113_04 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD0LF_1RE0LB_1LF0RA_1LA1LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD0RF_1LE0RB_1RF0LA_1RA1RB_0RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5113_05 : ~halts (TM_from_str "1RB0LG_1LC0LF_0RD1LD_0LE0RB_1LB---_1RG1LA_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_0LD1RD_0RE0LB_1RB---_1LG1RA_1LC0RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5113_06 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LC_---1RE_1LE0RF_1LB1RB_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1RC_---1LE_1RE0LF_1RB1LB_1RC1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5113_07 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LD0LC_1RE0LA_0RF0LA_0RB1RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_0RD0RC_1LE0RA_0LF0RA_0LB1LF_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5113_08 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RF0LD_1LA0LA_0RB0RC_---0RA_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LF0RD_1RA0RA_0LB0LC_---0LA_1RC1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5113_09 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RF0LD_1LA0LA_0RB0RC_---0RA_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LF0RD_1RA0RA_0LB0LC_---0LA_1RC1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5113_10 : ~halts (TM_from_str "1RB0LG_1RC0LB_0RD0RE_1LD1LB_---1RF_1RA1LD_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RB_0LD0LE_1RD1RB_---1LF_1LA1RD_1RF0RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5113_11 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RF_0LA0LE_1RD1LD_1RB---_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LF_0RA0RE_1LD1RD_1LB---_1LB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5113_12 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RF_0LF0LE_0LF1LD_1RB0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LF_0RF0RE_0RF1RD_1LB0RA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5113_13 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0LF_1LF0LB_1LA1LD_0LE0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD0RF_1RF0RB_1RA1RD_0RE0LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5113_14 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RF_0LF0LE_0LF1LD_1RB0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LF_0RF0RE_0RF1RD_1LB0RA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5113_15 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RF_0LF0LE_0LF1LD_1RB0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LF_0RF0RE_0RF1RD_1LB0RA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5113_16 : ~halts (TM_from_str "1RB0RA_0LC0RC_0LF1LD_0LE1LG_1RA0LC_0RE1LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LC_0RF1RD_0RE1RG_1LA0RC_0LE1RF_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5113_17 : ~halts (TM_from_str "1RB0RA_0LC1LB_1LE1LD_0RE1LG_1RA1RF_1RA1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RB_1RE1RD_0LE1RG_1LA1LF_1LA1RD_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5113_18 : ~halts (TM_from_str "1RB0RA_0LC1LB_1LF1LD_0RE1LG_---1RF_1RA1RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RB_1RF1RD_0LE1RG_---1LF_1LA1LC_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5113_19 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_1RC1LE_0RF0LC_1LB0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_1LA1RD_1LC1RE_0LF0RC_1RB0LG_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5113_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RE1LD_1RC0LE_0LD1LF_1RB0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0LE1RD_1LC0RE_0RD1RF_1LB0RG_---0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5113_21 : ~halts (TM_from_str "1RB0RA_1RC0LC_1LD1RA_1RF0LE_0RB1LE_0LD1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RC_1RD1LA_1LF0RE_0LB1RE_0RD1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5113_22 : ~halts (TM_from_str "1RB0RB_1LC0LD_1RE0LD_1RC1LB_1RG0RF_1RA1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_1LE0RD_1LC1RB_1LG0LF_1LA1LA_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5113_23 : ~halts (TM_from_str "1RB0RB_1LC1LG_1RF0RD_1LG1LE_0LB---_1RA0RF_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RG_1LF0LD_1RG1RE_0RB---_1LA0LF_0LD1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5113_24 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA1LD_1RE0LC_---1RB_0RG1RD_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA1RD_1LE0RC_---1LB_0LG1LD_1RB0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
