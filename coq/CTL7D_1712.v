(* CTL7D_1712.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1712) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1712_00 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RE1LD_1LC1LB_---0RF_1RA1LG_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0LE1RD_1RC1RB_---0LF_1LA1RG_1LE0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1712_01 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0RD_1RC0LE_1LF1RE_0RB0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0LD_1LC0RE_1RF1LE_0LB0RC_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1712_02 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF1LD_0LE0LC_0LB1LA_0RE---_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RF1RD_0RE0RC_0RB1RA_0LE---_0LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1712_03 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LC_0LE0LD_1RE0RF_1RA0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD0RC_0RE0RD_1LE0LF_1LA0RF_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1712_04 : ~halts (TM_from_str "1RB0RG_1LC1RG_1LA1LD_0LE0LB_1LF0RE_0LC---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_1RA1RD_0RE0RB_1RF0LE_0RC---_0LA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1712_05 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0LF_1LE0RE_1RA1LC_0LA0LC_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD0RF_1RE0LE_1LA1RC_0RA0RC_0RC1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1712_06 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1RA_0LE1LF_0RF0LD_1RC1LD_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD1LA_0RE1RF_0LF0RD_1LC1RD_1RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1712_07 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD1RE_0RG1LB_1RF0LC_0RC0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD1LE_0LG1RB_1LF0RC_0LC0RG_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1712_08 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD1RA_1RE0LD_1LF0RC_1LD0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_1RD1LA_1LE0RD_1RF0LC_1RD0RF_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1712_09 : ~halts (TM_from_str "1RB0RG_1RC0LD_1RD0LF_1RE0RC_1LF1RA_1LC0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1LD0RF_1LE0LC_1RF1LA_1RC0RC_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1712_10 : ~halts (TM_from_str "1RB0RG_1RC0LE_0RD---_1RE1LE_1LF0RA_0LB0LF_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0LD---_1LE1RE_1RF0LA_0RB0RF_0LD0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1712_11 : ~halts (TM_from_str "1RB0RG_1RC0LE_0RD1RF_1LE---_1LB0LB_1LA0RG_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0LD1LF_1RE---_1RB0RB_1RA0LG_1RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1712_12 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD1RA_1RE1LE_1RF0LD_0RA0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD1LA_1LE1RE_1LF0RD_0LA0RE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1712_13 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD0RF_1RF1LE_1RB0LE_0RA1RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD0LF_1LF1RE_1LB0RE_0LA1LE_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1712_14 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LA_0LF0LE_0LC1LE_0RA0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RA_0RF0RE_0RC1RE_0LA0RD_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1712_15 : ~halts (TM_from_str "1RB0RG_1RC1LC_0RD0RF_1LE0LG_1LB0RD_1RA0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RC_0LD0LF_1RE0RG_1RB0LD_1LA0LB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1712_16 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RC_1LF1RA_1LC0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RD_1LD0RF_1LE0LC_1RF1LA_1RC0RC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1712_17 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_---1LE_1RC1RB_0LB0RB_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD0LA_---1RE_1LC1LB_0RB0LB_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1712_18 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RF_1RA0LE_1LD0LD_1LE0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD0LF_1LA0RE_1RD0RD_1RE0LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1712_19 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0RA_0LA0LE_0LA0RF_0LC1RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0LA_0RA0RE_0RA0LF_0RC1LC_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1712_20 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD0RE_0RB0LE_1LC0LF_1LC---_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LG_1RD0LE_0LB0RE_1RC0RF_1RC---_0LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1712_21 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RF_1RE0LG_0LF1RB_1RC1LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LF_1LE0RG_0RF1LB_1LC1RB_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1712_22 : ~halts (TM_from_str "1RB1LA_0LC0LB_1LE1RD_1RC0RC_1LG1RF_---0RE_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RB_1RE1LD_1LC0LC_1RG1LF_---0LE_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1712_23 : ~halts (TM_from_str "1RB1LA_0LC1LE_---1RD_1LE1RG_1LA0LF_1RG0LG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RE_---1LD_1RE1LG_1RA0RF_1LG0RG_0LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1712_24 : ~halts (TM_from_str "1RB1LA_0RC0LD_1RD0RG_1RE1LG_1LF0RA_---0LB_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RD_1LD0LG_1LE1RG_1RF0LA_---0RB_0RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
