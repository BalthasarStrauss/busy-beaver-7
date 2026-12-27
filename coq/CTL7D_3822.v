(* CTL7D_3822.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3822) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3822_00 : ~halts (TM_from_str "1RB0LF_1RC1RC_0RD---_0LD0RE_1RF1RG_1LA1LG_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_0LD---_0RD0LE_1LF1LG_1RA1RG_0LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3822_01 : ~halts (TM_from_str "1RB0LG_0LC---_1LD1LC_1RE0LA_1RA0RF_1RC0RD_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RD1RC_1LE0RA_1LA0LF_1LC0LD_0LB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3822_02 : ~halts (TM_from_str "1RB0LG_0LC0LA_1LD1LB_1RE1RC_0RB1RF_0RG---_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RA_1RD1RB_1LE1LC_0LB1LF_0LG---_0LD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3822_03 : ~halts (TM_from_str "1RB0LG_0LC1LA_---1RD_1RE1LD_1LF0RD_1LA1LF_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RA_---1LD_1LE1RD_1RF0LD_1RA1RF_1RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3822_04 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RD1LC_1RA1LE_---0LF_0RB0LD_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LB_1LD1RC_1LA1RE_---0RF_0LB0RD_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3822_05 : ~halts (TM_from_str "1RB0LG_0LC1RD_1RB1LA_0RE0RC_1LF0RG_1LC---_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_1LB1RA_0LE0LC_1RF0LG_1RC---_1LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3822_06 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA0LD_1LC0RF_1RD1LE_0RE0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_1RA0RD_1RC0LF_1LD1RE_0LE0LE_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3822_07 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RB1RD_1LE---_1RF1RE_1LA0RC_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LF_1LB1LD_1RE---_1LF1LE_1RA0LC_1RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3822_08 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD1RF_1LE---_0LA1LF_1LE0RB_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD1LF_1RE---_0RA1RF_1RE0LB_1LB1RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3822_09 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RG_1LE1LG_0RF0LC_---1RB_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LG_1RE1RG_0LF0RC_---1LB_0RD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3822_10 : ~halts (TM_from_str "1RB0LG_0RC0RD_1RD1RG_0LE0RE_0RA0LF_1LE---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1LD1LG_0RE0LE_0LA0RF_1RE---_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3822_11 : ~halts (TM_from_str "1RB0LG_0RC1LF_1RD---_1RE0LA_1RF1RC_1LA1RD_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1LD---_1LE0RA_1LF1LC_1RA1LD_1LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3822_12 : ~halts (TM_from_str "1RB0LG_0RC1RC_1RD1LF_1LE0RB_0LB1LE_1RB0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LC_1LD1RF_1RE0LB_0RB1RE_1LB0RA_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3822_13 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LC0LD_1LE0RD_1LA1LC_0LA0RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RC0RD_1RE0LD_1RA1RC_0RA0LF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3822_14 : ~halts (TM_from_str "1RB0LG_1LC0LD_0RD1LB_---1LE_0RF0RC_0RA1RF_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_0LD1RB_---1RE_0LF0LC_0LA1LF_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3822_15 : ~halts (TM_from_str "1RB0LG_1LC0LG_---0LD_1RE0LE_0RF1LC_1LA1RE_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RG_---0RD_1LE0RE_0LF1RC_1RA1LE_1LB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3822_16 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LE1LD_1LA---_0RA1LF_0LC1RB_0RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RE1RD_1RA---_0LA1RF_0RC1LB_0LG0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3822_17 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RD1LA_1LE0LD_1LF---_1LA0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_0LD1RA_1RE0RD_1RF---_1RA0RD_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3822_18 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LA1LA_1RE1LA_1RF0RC_1RA---_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0RA1RA_1LE1RA_1LF0LC_1LA---_0RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3822_19 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RG1LD_0RE0LC_1RF1LE_---1RA_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LG1RD_0LE0RC_1LF1RE_---1LA_1RE1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3822_20 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RE0LD_1LE1LB_1LA1RE_1RB1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0LE0RD_1RE1RB_1RA1LE_1LB1LA_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3822_21 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LC_0RE---_1LA1LE_0RB1LA_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RD0RC_0LE---_1RA1RE_0LB1RA_1RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3822_22 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LE1RD_---0RB_0LF0RB_1LA0LF_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RE1LD_---0LB_0RF0LB_1RA0RF_0RC0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3822_23 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LF1LD_1RE1LC_0RC1RF_0RA1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_0RF1RD_1LE1RC_0LC1LF_0LA1LA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3822_24 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RF1LD_0RE1LA_---1RC_1LD0RC_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LF1RD_0LE1RA_---1LC_1RD0LC_0RD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
