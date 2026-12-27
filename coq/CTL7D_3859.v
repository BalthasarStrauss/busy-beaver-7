(* CTL7D_3859.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3859) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3859_00 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LF0LD_0LE0LC_1RE0RB_1LD1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1RF0RD_0RE0RC_1LE0LB_1RD1LD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3859_01 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RA1LD_1LE---_0RF0LF_1LA1LB_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1LA1RD_1RE---_0LF0RF_1RA1RB_0LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3859_02 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RD1RC_1LA0RE_0RF0LA_0LD1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1LD1LC_1RA0LE_0LF0RA_0RD1LB_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3859_03 : ~halts (TM_from_str "1RB0LE_1LC1LF_1LD0LB_1RE1LG_0RC0RF_1LB0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_1RD0RB_1LE1RG_0LC0LF_1RB0LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3859_04 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RF0LD_1LA0LA_0LB0RC_0LB0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1LF0RD_1RA0RA_0RB0LC_0RB0LG_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3859_05 : ~halts (TM_from_str "1RB0LE_1LC1RD_---1LD_1LA0RD_1LF1LF_1LG0LA_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_---1RD_1RA0LD_1RF1RF_1RG0RA_0RA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3859_06 : ~halts (TM_from_str "1RB0LE_1LC1RD_---1LD_1LA0RD_1LF1LF_1LG0LA_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_---1RD_1RA0LD_1RF1RF_1RG0RA_1LE0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3859_07 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LD0LC_1RE1LA_1RE1LF_1LG0RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0RD0RC_1LE1RA_1LE1RF_1RG0LB_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3859_08 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RF1RD_0RF1RE_0LA0LB_1LA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0LF1LD_0LF1LE_0RA0RB_1RA1LG_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3859_09 : ~halts (TM_from_str "1RB0LE_1LC1RG_0RA0LD_1LE---_0LF0RC_0RA0LC_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_0LA0RD_1RE---_0RF0LC_0LA0RC_0LF1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3859_10 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RA1LD_0LB1LC_1RF1LE_---0RC_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1LA1RD_0RB1RC_1LF1RE_---0LC_0LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3859_11 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RA_1RF1LA_1RD0LA_0LF1RG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0LA_1LF1RA_1LD0RA_0RF1LG_1RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3859_12 : ~halts (TM_from_str "1RB0LE_1RC0LB_1LD0RG_0LE0LA_1RF0LA_1RB---_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RB_1RD0LG_0RE0RA_1LF0RA_1LB---_0LD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3859_13 : ~halts (TM_from_str "1RB0LE_1RC0LB_1RD1RG_1LE1RF_1LA0RD_1RE0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RB_1LD1LG_1RE1LF_1RA0LD_1LE0LB_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3859_14 : ~halts (TM_from_str "1RB0LE_1RC0LG_1RD1LB_0LA1LD_0RG1LF_---0RD_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RG_1LD1RB_0RA1RD_0LG1RF_---0LD_1RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3859_15 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RD_0RF0LA_1LA0LA_0RG0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LD_0LF0RA_1RA0RA_0LG0RE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3859_16 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0LC_1LA0RE_0RF0LA_0LD1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0RC_1RA0LE_0LF0RA_0RD1LG_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3859_17 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RC_1LB1RG_1LA0LF_1LE1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LC_1RB1LG_1RA0RF_1RE1RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3859_18 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RG_1RB1LA_0RF0LC_0LB---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD0LG_1LB1RA_0LF0RC_0RB---_0RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3859_19 : ~halts (TM_from_str "1RB0LE_1RC0RE_0LD0RB_1LA1LD_0RA1LF_0LG---_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_0RD0LB_1RA1RD_0LA1RF_0RG---_1LG0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3859_20 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD0RA_1LE1LE_1LA0LD_1LB0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD0LA_1RE1RE_1RA0RD_1RB0LG_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3859_21 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RF_0LE0LA_1RA0LA_0RD1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LF_0RE0RA_1LA0RA_0LD1LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3859_22 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD---_1LE0LE_1RF0LD_1RG0RE_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD---_1RE0RE_1LF0RD_1LG0LE_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3859_23 : ~halts (TM_from_str "1RB0LE_1RC1RC_1LD0LF_1LE1LD_1RF0LC_1LG0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_1RD0RF_1RE1RD_1LF0RC_1RG0LA_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3859_24 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD---_0RG1LE_1LD1LF_0LE0LA_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD---_0LG1RE_1RD1RF_0RE0RA_0RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
