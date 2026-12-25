(* CTL7D_514.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 514) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_514_00 : ~halts (TM_from_str "1RB0RA_0RC---_1RD1RA_0LE0LD_1RD1LF_1LG0LD_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC---_1LD1LA_0RE0RD_1LD1RF_1RG0RD_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_514_01 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RF_1LE0LG_0LF0LB_1RA1LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RC_0RD0LF_1RE0RG_0RF0RB_1LA1RC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_514_02 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0RA_1RE1LE_1LE0LF_0LG1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0LA_1LE1RE_1RE0RF_0RG1RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_514_03 : ~halts (TM_from_str "1RB0RA_0RC0LE_0LD1RA_1LB1LF_0LD1LD_0LG0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RE_0RD1LA_1RB1RF_0RD1RD_0RG0RC_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_514_04 : ~halts (TM_from_str "1RB0RA_0RC0LF_0LD1LG_1LE0LD_1RA1LC_---0RE_1RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RF_0RD1RG_1RE0RD_1LA1RC_---0LE_1LG1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_514_05 : ~halts (TM_from_str "1RB0RA_0RC0LF_0RD1RA_1RE0RB_0LB---_1LG1LF_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RF_0LD1LA_1LE0LB_0RB---_1RG1RF_1RB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_514_06 : ~halts (TM_from_str "1RB0RA_0RC0LF_1RD1LF_1LE1RG_0LF0LE_1RA1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RF_1LD1RF_1RE1LG_0RF0RE_1LA1RE_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_514_07 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD---_1RE1LC_1LF0LB_1RA0LE_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RG_0RD---_1LE1RC_1RF0RB_1LA0RE_0RD0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_514_08 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD1RA_1RE1LC_0LF0LA_---1LD_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RG_0RD1LA_1LE1RC_0RF0RA_---1RD_1RE0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_514_09 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LD0RG_0RE0LF_1RA1LC_1LG---_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LD_1RD0LG_0LE0RF_1LA1RC_1RG---_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_514_10 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD0RG_1LE1RA_0RD0LF_1LG---_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LE_1RD0LG_1RE1LA_0LD0RF_1RG---_0RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_514_11 : ~halts (TM_from_str "1RB0RA_0RC0RF_0RD1LF_1LD0LE_1RA1RG_1LE0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LF_0LD1RF_1RD0RE_1LA1LG_1RE0RF_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_514_12 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LC1RD_1RA0LE_1LB0LD_1RC1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LF_1RC1LD_1LA0RE_1RB0RD_1LC1LG_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_514_13 : ~halts (TM_from_str "1RB0RA_0RC0RF_1RD---_0LE1RG_0LB1LE_0LD0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LF_1LD---_0RE1LG_0RB1RE_0RD0RG_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_514_14 : ~halts (TM_from_str "1RB0RA_0RC0RF_1RD0LF_0RE1RA_1RF0RG_1LC0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LF_1LD0RF_0LE1LA_1LF0LG_1RC0RF_0LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_514_15 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0LC_1LE0LC_1RF0LD_0LA0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LG_1RD0RC_1RE0RC_1LF0RD_0RA0LE_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_514_16 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LC_1LE0RE_0LF0LC_1RA1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LG_1RD1RC_1RE0LE_0RF0RC_1LA1LB_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_514_17 : ~halts (TM_from_str "1RB0RA_0RC0RG_1RD1LF_1LE0LF_0LG0LF_0LD0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LG_1LD1RF_1RE0RF_0RG0RF_0RD0RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_514_18 : ~halts (TM_from_str "1RB0RA_0RC1LB_0LD1RA_0LE0LF_1RC1LD_0RA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RB_0RD1LA_0RE0RF_1LC1RD_0LA0RG_1RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_514_19 : ~halts (TM_from_str "1RB0RA_0RC1LE_1LD0RG_0RB0RA_0LF---_1LB1LG_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RE_1RD0LG_0LB0LA_0RF---_1RB1RG_1RF1LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_514_20 : ~halts (TM_from_str "1RB0RA_0RC1LG_1LD0RF_0LE0RA_1LB1LF_1LE1RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RG_1RD0LF_0RE0LA_1RB1RF_1RE1LC_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_514_21 : ~halts (TM_from_str "1RB0RA_0RC1LG_1RD0LF_1RE1RB_1LF---_1LC1LB_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RG_1LD0RF_1LE1LB_1RF---_1RC1RB_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_514_22 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD0LE_0LE---_0RA0LF_1LE0LG_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD0RE_0RE---_0LA0RF_1RE0RG_1RB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_514_23 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD0LE_0LE---_0RA0LF_1LE0LG_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD0RE_0RE---_0LA0RF_1RE0RG_1LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_514_24 : ~halts (TM_from_str "1RB0RA_0RC1RF_1LD1RB_0LE0LD_---1LF_1RA0LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LF_1RD1LB_0RE0RD_---1RF_1LA0RG_1RF1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
