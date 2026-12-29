(* CTL7D_6590.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6590) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6590_00 : ~halts (TM_from_str "1RB0RG_0RC1RA_1RD0RD_0LE1RC_0RF1LE_1RB1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1LD0LD_0RE1LC_0LF1RE_1LB1RD_---0RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6590_01 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RE0RD_0LB0LE_1LD1RF_0RA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LE0LD_0RB0RE_1RD1LF_0LA0LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6590_02 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RF0RD_0LB0LE_1LD1RF_0RA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LF0LD_0RB0RE_1RD1LF_0LA0LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6590_03 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1RD_1LE0RB_0LF0RD_0RA0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE1LD_1RE0LB_0RF0LD_0LA0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6590_04 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LB0LF_1RF0LE_1LD0LE_1LE1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RB0RF_1LF0RE_1RD0RE_1RE1RA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6590_05 : ~halts (TM_from_str "1RB0RG_1RC1LB_1RD1LA_1RE0RB_1RF---_1LF0LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_1LD1RA_1LE0LB_1LF---_1RF0RG_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6590_06 : ~halts (TM_from_str "1RB1LA_1RC0LB_1RD---_1RE0LG_1LA0RF_0LE1RG_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1LD---_1LE0RG_1RA0LF_0RE1LG_0LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6590_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD0LC_1RE1LC_1LD0RF_---1RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LB_1LD0RC_1LE1RC_1RD0LF_---1LG_0LA1LD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6590_08 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD---_0RE0LF_1LF0RG_0LA0LD_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1LD---_0LE0RF_1RF0LG_0RA0RD_1LE1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6590_09 : ~halts (TM_from_str "1RB1LB_1LC0LG_0RE1RD_0RF0LA_0LA1RC_1LG0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RG_0LE1LD_0LF0RA_0RA1LC_1RG0LG_1RC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6590_10 : ~halts (TM_from_str "1RB1LC_0LC---_1RC1LD_1LE0LA_0RF0LC_1RG0RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC---_1LC1RD_1RE0RA_0LF0RC_1LG0LG_1LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6590_11 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0RF_1LE0LG_1LG1RC_1RE1RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_0RD0LF_1RE0RG_1RG1LC_1LE1LG_1LA0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6590_12 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0LE_0LA0LB_0RA---_1LG0LC_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0RE_0RA0RB_0LA---_1RG0RC_1LG0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6590_13 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LE_0LA0LB_0RA---_0RB0LG_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RE_0RA0RB_0LA---_0LB0RG_0LD1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6590_14 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD1LE_1LE---_1RB1RA_0RA1RG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD1RE_1RE---_1LB1LA_0LA1LG_1LF0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6590_15 : ~halts (TM_from_str "1RB1LC_1RC0RA_1RD0RG_0LE0RB_0LA1LF_1LE0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LA_1LD0LG_0RE0LB_0RA1RF_1RE0RE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6590_16 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD0LG_0LE1RG_1RD0LF_1LE0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD0RG_0RE1LG_1LD0RF_1RE0RG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6590_17 : ~halts (TM_from_str "1RB1LD_1LC0LB_0RD0LB_1RD1RE_0RF---_1RG0RF_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RB_0LD0RB_1LD1LE_0LF---_1LG0LF_0LA0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6590_18 : ~halts (TM_from_str "1RB1LE_1LC---_1LE1RD_1RA0RC_0LA1LF_1LG0RF_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1RE1LD_1LA0LC_0RA1RF_1RG0LF_1RB0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6590_19 : ~halts (TM_from_str "1RB1LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_0LG1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_0RG1LF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6590_20 : ~halts (TM_from_str "1RB1LG_1LB0LC_1LD0RE_1RE0LD_1LF0RC_0LC0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB0RC_1RD0LE_1LE0RD_1RF0LC_0RC0RA_---0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6590_21 : ~halts (TM_from_str "1RB1RA_0RC0LG_1RD0LA_1LE0RB_---1LF_1LG1LE_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RG_1LD0RA_1RE0LB_---1RF_1RG1RE_1LC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6590_22 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_0LE1RG_0RF1LE_0RA1LD_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_0RE1LG_0LF1RE_0LA1RD_1RA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6590_23 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_0LE1RG_0RF1LE_1LB1LD_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_0RE1LG_0LF1RE_1RB1RD_1RA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6590_24 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD0RA_0LE1LG_1LB1LE_---0LE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1LD0LA_0RE1RG_1RB1RE_---0RE_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
