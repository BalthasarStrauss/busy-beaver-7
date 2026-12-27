(* CTL7D_5571.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5571) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5571_00 : ~halts (TM_from_str "1RB1LG_0LC0LD_---1LA_1RF0RE_1RD1LB_1RA1RD_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RD_---1RA_1LF0LE_1LD1RB_1LA1LD_1RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5571_01 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LE1LD_1LB0LD_0LF---_1RA1RF_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1RE1RD_1RB0RD_0RF---_1LA1LF_0RF1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5571_02 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RF_0LE0LA_0RA0RB_1RC1RF_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1RD1LF_0RE0RA_0LA0LB_1LC1LF_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5571_03 : ~halts (TM_from_str "1RB1LG_1LC1RB_0RE1LD_1LA1LE_0LF0LC_1RG0RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_0LE1RD_1RA1RE_0RF0RC_1LG0LC_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5571_04 : ~halts (TM_from_str "1RB1LG_1RC0LA_1LD1RG_0LE0LD_1RE0LF_0RF0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1RD1LG_0RE0RD_1LE0RF_0LF0LA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5571_05 : ~halts (TM_from_str "1RB1LG_1RC0RE_0RD0LA_1RE---_1LB0RF_1LF0RB_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_0LD0RA_1LE---_1RB0LF_1RF0LB_0RG1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5571_06 : ~halts (TM_from_str "1RB1LG_1RC1RB_0LD0RA_---1LE_1RA0LF_1LA0LC_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_0RD0LA_---1RE_1LA0RF_1RA0RC_1LE0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5571_07 : ~halts (TM_from_str "1RB1LG_1RC1RD_0LB---_1RE1RA_1LF0RE_1LA0LA_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_0RB---_1LE1LA_1RF0LE_1RA0RA_0LB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5571_08 : ~halts (TM_from_str "1RB1RA_0LC0RE_0LD1LD_0RA0LE_1LF0LG_1LC---_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LE_0RD1RD_0LA0RE_1RF0RG_1RC---_0LD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5571_09 : ~halts (TM_from_str "1RB1RA_0LC0RG_---1LD_0RD1LE_0LF0LB_0RA0LD_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LG_---1RD_0LD1RE_0RF0RB_0LA0RD_1RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5571_10 : ~halts (TM_from_str "1RB1RA_0RC0LG_1LC1LD_1LE1LG_0LF0RA_1LG---_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RG_1RC1RD_1RE1RG_0RF0LA_1RG---_1LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5571_11 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LD0RA_1LE0LF_0LG0LF_0RE0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RB_0RD0LA_1RE0RF_0RG0RF_0LE0RD_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5571_12 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LD0RA_1LE0LF_1LG0LF_1LA0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RB_0RD0LA_1RE0RF_1RG0RF_1RA0RD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5571_13 : ~halts (TM_from_str "1RB1RA_1LC---_1LD1RC_0RA1LE_0RC1LF_1RA0LG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC---_1RD1LC_0LA1RE_0LC1RF_1LA0RG_0LD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5571_14 : ~halts (TM_from_str "1RB1RA_1LC0LB_1RE1LD_1LA1LG_1RF0RC_1RD0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RB_1LE1RD_1RA1RG_1LF0LC_1LD0LG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5571_15 : ~halts (TM_from_str "1RB1RA_1LC0LD_0LG1LD_1LE1LF_1LF---_0RA0LB_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_0RG1RD_1RE1RF_1RF---_0LA0RB_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5571_16 : ~halts (TM_from_str "1RB1RA_1LC0LD_1RF1LD_0RA1LE_0RC0LB_0RG1RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_1LF1RD_0LA1RE_0LC0RB_0LG1LC_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5571_17 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LF0LD_1LE0RA_1RD0RA_0LC1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RF0RD_1RE0LA_1LD0LA_0RC1RG_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5571_18 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LD1LD_0RB1LG_1LF0LC_0RA---_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RD1RD_0LB1RG_1RF0RC_0LA---_0RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5571_19 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LA1LD_1LE0LG_0RB0LB_1RB1RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0RA1RD_1RE0RG_0LB0RB_1LB1LC_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5571_20 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LE1LD_1LE0LC_0RB1LB_1RG1RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1RE1RD_1RE0RC_0LB1RB_1LG1LC_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5571_21 : ~halts (TM_from_str "1RB1RA_1LC1LE_0LG0LD_1RE0LC_0LF0RA_---0RB_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_0RG0RD_1LE0RC_0RF0LA_---0LB_0LA0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5571_22 : ~halts (TM_from_str "1RB1RA_1LC1LE_0RA0LD_1LC1LG_1LF0RE_1LD---_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_0LA0RD_1RC1RG_1RF0LE_1RD---_1RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5571_23 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LD0LC_0RE0LF_---0RA_1LG0RG_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1RD0RC_0LE0RF_---0LA_1RG0LG_0RB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5571_24 : ~halts (TM_from_str "1RB1RA_1LC1LG_0LF0LD_0RE0LC_1LC---_0RA0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0RF0RD_0LE0RC_1RC---_0LA0RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
