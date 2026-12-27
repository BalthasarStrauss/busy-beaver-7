(* CTL7D_5166.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5166) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5166_00 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LC_---1RE_1LE0RF_1LG1RB_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1RC_---1LE_1RE0LF_1RG1LB_1RC1LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5166_01 : ~halts (TM_from_str "1RB0LG_1LC1RB_0RF0LD_1LE0RB_0LC0LA_1LA1RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_0LF0RD_1RE0LB_0RC0RA_1RA1LD_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5166_02 : ~halts (TM_from_str "1RB0LG_1LC1RB_0RF0LD_1LE0RB_0LC0LA_1LG1RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_0LF0RD_1RE0LB_0RC0RA_1RG1LD_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5166_03 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RE1LD_1RC0LE_0LD1LA_1RB0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0LE1RD_1LC0RE_0RD1RA_1LB0LA_---0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5166_04 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RE1LD_1RC0LE_0LD1LA_1RB0RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0LE1RD_1LC0RE_0RD1RA_1LB0LF_---0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5166_05 : ~halts (TM_from_str "1RB0LG_1RC---_0RD1LC_1LD1RE_0RC1RF_1RE1LA_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD1RC_1RD1LE_0LC1LF_1LE1RA_1RF0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5166_06 : ~halts (TM_from_str "1RB0LG_1RC---_0RD1RE_1LD1RE_0RC1RF_1RE1LA_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD1LE_1RD1LE_0LC1LF_1LE1RA_1RF0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5166_07 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1LA_1LB1LE_---1LF_1LC0LD_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1RA_1RB1RE_---1RF_1RC0RD_1LA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5166_08 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RB_1LB1LE_---1LF_1LA1RA_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LB_1RB1RE_---1RF_1RA1LA_0RB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5166_09 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD1RF_1LE1RB_0LA0LC_0RB0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1RD1LF_1RE1LB_0RA0RC_0LB0RC_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5166_10 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0LA_1RB0LE_1RA1LC_0RD0LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0RA_1LB0RE_1LA1RC_0LD0RC_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5166_11 : ~halts (TM_from_str "1RB0RA_0LC1LB_1LF1LD_0RE1LE_1LG1RF_1RA0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RB_1RF1RD_0LE1RE_1RG1LF_1LA0LD_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5166_12 : ~halts (TM_from_str "1RB0RA_1LC---_1RD1RC_0LE0RG_0LA1LF_1LE0LE_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC---_1LD1LC_0RE0LG_0RA1RF_1RE0RE_0RE0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5166_13 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD1LA_0LD1LE_0LF0LE_1RA---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LG_1RD1RA_0RD1RE_0RF0RE_1LA---_1RA0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5166_14 : ~halts (TM_from_str "1RB0RB_1LC0LD_1RD0LB_1LA1RE_0RF0LB_1RB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_1LD0RB_1RA1LE_0LF0RB_1LB1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5166_15 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LF1LD_0RE0LD_1LB0LB_1RA1LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_0RF1RD_0LE0RD_1RB0RB_1LA1RG_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5166_16 : ~halts (TM_from_str "1RB0RB_1RC0LE_1RD0LF_1LB1RA_---1LF_0LG1LC_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_1LD0RF_1RB1LA_---1RF_0RG1RC_0LB0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5166_17 : ~halts (TM_from_str "1RB0RC_0LC0LG_0RF1RD_1LE0RA_1LB1LD_1RD---_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RG_0LF1LD_1RE0LA_1RB1RD_1LD---_0RD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5166_18 : ~halts (TM_from_str "1RB0RC_0LC0RG_1LF1LD_0LE---_0RF0LF_1LA0LC_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_1RF1RD_0RE---_0LF0RF_1RA0RC_0LA1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5166_19 : ~halts (TM_from_str "1RB0RC_0RC0RF_0LD1LE_1LA0LG_1LD---_1RB0RA_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_0RD1RE_1RA0RG_1RD---_1LB0LA_1RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5166_20 : ~halts (TM_from_str "1RB0RC_0RC0RF_0LD1LE_1LA0LG_1LD---_1RB0RA_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_0RD1RE_1RA0RG_1RD---_1LB0LA_1RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5166_21 : ~halts (TM_from_str "1RB0RC_0RC1LF_1RD0LB_0RE1RA_1LA---_1LB0LG_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RF_1LD0RB_0LE1LA_1RA---_1RB0RG_0RC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5166_22 : ~halts (TM_from_str "1RB0RC_0RC1LF_1RD0LB_1RE1RA_1LF---_1LB0LG_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RF_1LD0RB_1LE1LA_1RF---_1RB0RG_0RC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5166_23 : ~halts (TM_from_str "1RB0RC_0RC1LG_1RD1RA_1LE1LA_0RA1LF_0RB---_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RG_1LD1LA_1RE1RA_0LA1RF_0LB---_1RD0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5166_24 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_1LE1LE_1LC1LG_0RA1RF_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_1RE1RE_1RC1RG_0LA1LF_1RF1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
