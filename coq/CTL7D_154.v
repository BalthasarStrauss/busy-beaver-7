(* CTL7D_154.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 154) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_154_00 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RB1RD_1LE0RA_0LG0LF_1LD1LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LA_0LB1LD_1RE0LA_0RG0RF_1RD1RF_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_154_01 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RB1RD_1LE0RA_1LG0LF_1LD1LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LA_0LB1LD_1RE0LA_1RG0RF_1RD1RF_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_154_02 : ~halts (TM_from_str "1RB1RC_1LA0RG_0RA1LD_0LF1RE_1LD0RD_0LC1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_0LA1RD_0RF1LE_1RD0LD_0RC1RF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_154_03 : ~halts (TM_from_str "1RB1RC_1LA1RA_1RE1LD_0LF0LC_0LE1RF_0RB1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LA_1LE1RD_0RF0RC_0RE1LF_0LB1LG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_154_04 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LD0RD_1LE1RA_1LF1LE_0RC0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1RD0LD_1RE1LA_1RF1RE_0LC0RF_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_154_05 : ~halts (TM_from_str "1RB1RC_1LB1LC_0RD1LE_1RA1RD_---0LF_1LC1LG_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB1RC_0LD1RE_1LA1LD_---0RF_1RC1RG_0RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_154_06 : ~halts (TM_from_str "1RB1RC_1LC---_0RA1LD_0LE0LG_0RF1LD_1RF1RC_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_0LA1RD_0RE0RG_0LF1RD_1LF1LC_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_154_07 : ~halts (TM_from_str "1RB1RC_1LC---_0RA1LD_0LE0LG_0RF1LD_1RF1RC_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_0LA1RD_0RE0RG_0LF1RD_1LF1LC_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_154_08 : ~halts (TM_from_str "1RB1RC_1LC0LA_1RE0LD_1RA0LF_0RD0RG_1LC0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RA_1LE0RD_1LA0RF_0LD0LG_1RC0RD_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_154_09 : ~halts (TM_from_str "1RB1RC_1LC0LB_1RA0LD_1LE0LG_1RF1LF_1LB0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RB_1LA0RD_1RE0RG_1LF1RF_1RB0LC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_154_10 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0LF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0RF1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_154_11 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE1LG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_154_12 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_154_13 : ~halts (TM_from_str "1RB1RC_1LC0LE_0RF1RD_1LE0LD_0RA1LG_1RE---_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_0LF1LD_1RE0RD_0LA1RG_1LE---_1LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_154_14 : ~halts (TM_from_str "1RB1RC_1LC0LE_1RA1LD_0RE0LC_1RF0LB_0RE1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_1LA1RD_0LE0RC_1LF0RB_0LE1LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_154_15 : ~halts (TM_from_str "1RB1RC_1LC0LG_0RF0LD_1LE0LA_0LB0RB_0RA1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_0LF0RD_1RE0RA_0RB0LB_0LA1RG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_154_16 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RA1LD_0RE0LB_---0LF_0RC0LA_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_1LA1RD_0LE0RB_---0RF_0LC0RA_0RE1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_154_17 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LB0LD_1LE---_1LF0LE_1RG0RC_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0RB0RD_1RE---_1RF0RE_1LG0LC_0LC0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_154_18 : ~halts (TM_from_str "1RB1RC_1LC0RA_1LG1LD_1RE0RG_1RA0LF_---1RD_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1RG1RD_1LE0LG_1LA0RF_---1LD_0RE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_154_19 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RD1LB_0RA0LE_1LF---_1RB0LG_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LD_0LD1RB_0LA0RE_1RF---_1LB0RG_0RD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_154_20 : ~halts (TM_from_str "1RB1RC_1LC0RE_0LD0RA_0LE0LB_0RF0LA_1RG---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_0RD0LA_0RE0RB_0LF0RA_1LG---_0LB1LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_154_21 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD0RA_1LG0LE_1LF1LB_0LA1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD0LA_1RG0RE_1RF1RB_0RA1LD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_154_22 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RF0LD_1RA0LG_0LC---_0RD0RC_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1LF0RD_1LA0RG_0RC---_0LD0LC_1RC0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_154_23 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RF0LD_1RA0LG_0LC---_0RD0RC_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1LF0RD_1LA0RG_0RC---_0LD0LC_1RC1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_154_24 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RE0LD_1LC1LG_---1RA_1RB0LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_0LE0RD_1RC1RG_---1LA_1LB0RG_1RF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
