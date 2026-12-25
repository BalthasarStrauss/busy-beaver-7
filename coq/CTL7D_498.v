(* CTL7D_498.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 498) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_498_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE1LD_1LC1LA_1RF1LF_1RB0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RE1RD_1RC1RA_1LF1RF_1LB0LC_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_498_01 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LF0LD_1LE1LG_1RB1LC_1RB0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RF0RD_1RE1RG_1LB1RC_1LB0LA_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_498_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RA0LD_1LE0LA_1RB1LD_0LF1RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0LA0RD_1RE0RA_1LB1RD_0RF1LC_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_498_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RB0LD_0LE0LA_0RB1LD_1RB1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0LB0RD_0RE0RA_0LB1RD_1LB1LF_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_498_04 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RF0LD_0LE0LA_0RC1LD_1RB1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0LF0RD_0RE0RA_0LC1RD_1LB1LF_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_498_05 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1LD_1RE0LC_1RA0LD_0LD1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA1RD_1LE0RC_1LA0RD_0RD1LE_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_498_06 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LB_0LE0RB_0RA1LA_1LB0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RD0RB_0RE0LB_0LA1RA_1RB0LE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_498_07 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LC_0LE0RB_1LF0LC_0RA0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RD0RC_0RE0LB_1RF0RC_0LA0LC_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_498_08 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LD_0RE---_1LA1LE_0RB1LA_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RD0RD_0LE---_1RA1RE_0LB1RA_1RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_498_09 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_0LE0LA_1RF1LB_1LE0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE1RD_0RE0RA_1LF1RB_1RE0LA_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_498_10 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_1LB1LA_1LA0LB_0RC0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE1RD_1RB1RA_1RA0RB_0LC0LD_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_498_11 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_1LB1LA_1LA0LB_0RC0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE1RD_1RB1RA_1RA0RB_0LC0LD_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_498_12 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LF0LD_1LE1RE_0LC0RB_0RA0RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RF0RD_1RE1LE_0RC0LB_0LA0LD_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_498_13 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RD0LC_0RE0LA_1LA1RC_0RG---_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1LD0RC_0LE0RA_1RA1LC_0LG---_1LE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_498_14 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RG1LD_0LE1LA_1LA---_0RA1RC_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1LG1RD_0RE1RA_1RA---_0LA1LC_1LA0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_498_15 : ~halts (TM_from_str "1RB0LG_1LC0RG_0LA1LD_0RE1LD_1LA0RF_0RB1RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_0RA1RD_0LE1RD_1RA0LF_0LB1LE_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_498_16 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LB0LD_1RE1LD_0RF0RC_1RA1RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_1RB0RD_1LE1RD_0LF0LC_1LA1LD_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_498_17 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LB0RD_0RB1RE_1LF0RD_0LA0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_1RB0LD_0LB1LE_1RF0LD_0RA0RE_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_498_18 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LC0LD_1RE1LD_0RF0RC_1RA1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_1RC0RD_1LE1RD_0LF0LC_1LA1LD_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_498_19 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LC0RD_0RB1RE_1LF0RD_0LA0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_1RC0LD_0LB1LE_1RF0LD_0RA0RE_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_498_20 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LC0RD_0RB1RE_1LF0RD_0LA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_1RC0LD_0LB1LE_1RF0LD_0RA0RG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_498_21 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LD0LB_0RE0LC_0RA1RF_1RE0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_1RD0RB_0LE0RC_0LA1LF_1LE0LC_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_498_22 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LD1LB_0RD0LE_0LF---_1RG0LC_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_1RD1RB_0LD0RE_0RF---_1LG0RC_0LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_498_23 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LD1LB_0RE1RA_1RF1RE_0LC1RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_1RD1RB_0LE1LA_1LF1LE_0RC1LD_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_498_24 : ~halts (TM_from_str "1RB0LG_1LC0RG_1RB1LD_1RE1LC_0RF1RE_1RA---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_1LB1RD_1LE1RC_0LF1LE_1LA---_0RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
