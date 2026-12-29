(* CTL7D_6897.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6897) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6897_00 : ~halts (TM_from_str "1RB0LD_1LB1LC_1RA1RE_1LB1RC_1LD0RF_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1RC_1LA1LE_1RB1LC_1RD0LF_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6897_01 : ~halts (TM_from_str "1RB0LD_1LB1LC_1RA1RE_1LE1RC_1LB0RF_---0RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1RC_1LA1LE_1RE1LC_1RB0LF_---0LG_0LB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6897_02 : ~halts (TM_from_str "1RB0LD_1LB1LC_1RA1RE_1RA1RD_0LG0RF_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1RC_1LA1LE_1LA1LD_0RG0LF_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6897_03 : ~halts (TM_from_str "1RB0LD_1LB1LC_1RD1RA_0RE1RD_0RF0RG_0RB0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1RC_1LD1LA_0LE1LD_0LF0LG_0LB0RB_---1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6897_04 : ~halts (TM_from_str "1RB0LD_1LC0RA_0LA1RA_1RA1LE_1RC0LF_---1LG_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_0RA1LA_1LA1RE_1LC0RF_---1RG_1RC0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6897_05 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LF1RD_1LA1LE_---1LB_1RB0RC_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_1RF1LD_1RA1RE_---1RB_1LB0LC_0LA1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6897_06 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LE1LA_1LF0LE_1RE0RB_0LC0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0RE1RA_1RF0RE_1LE0LB_0RC0RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6897_07 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LE1LA_1LF0LE_1RE0RB_0RD1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0RE1RA_1RF0RE_1LE0LB_0LD1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6897_08 : ~halts (TM_from_str "1RB0LD_1RC---_0RD0LG_1RE0RF_0LF0RG_0LA1LE_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_0LD0RG_1LE0LF_0RF0LG_0RA1RE_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6897_09 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RG_0LE1RC_1RF1LE_1RB0LA_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1LD0LG_0RE1LC_1LF1RE_1LB0RA_0LA1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6897_10 : ~halts (TM_from_str "1RB0LD_1RC0LA_1RD0RE_1LB1RD_1RF---_0RB1RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1LD0LE_1RB1LD_1LF---_0LB1LG_1LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6897_11 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LA0RF_1RE1LE_0LA0LE_0RG---_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RC_1RA0LF_1LE1RE_0RA0RE_0LG---_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6897_12 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA1RC_0LG0LE_0LF0LB_1RF0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA1LC_0RG0RE_0RF0RB_1LF0LA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6897_13 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RD_1LA0LD_0LF0RF_0RB1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LD_1RA0RD_0RF0LF_0LB1LG_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6897_14 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0LG_1LB1LE_1LF1LC_0RA1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0RG_1RB1RE_1RF1RC_0LA1LA_---1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6897_15 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA1RE_1LA1LD_0RG1RF_0RB1RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA1LE_1RA1RD_0LG1LF_0LB1LC_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6897_16 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RC_---1LE_1LF1LB_1LB0LG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA0LC_---1RE_1RF1RB_1RB0RG_1RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6897_17 : ~halts (TM_from_str "1RB0LD_1RC1RB_0RD0RB_1LE1RE_1LA1LF_---1LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_0LD0LB_1RE1LE_1RA1RF_---1RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6897_18 : ~halts (TM_from_str "1RB0LE_0LC1LA_1RC0RD_1LB1RD_1LF0LC_0RE0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RA_1LC0LD_1RB1LD_1RF0RC_0LE0RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6897_19 : ~halts (TM_from_str "1RB0LE_0LC1LG_1LD1LC_1RE0LB_0RF1RE_1LE1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RG_1RD1RC_1LE0RB_0LF1LE_1RE1LA_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6897_20 : ~halts (TM_from_str "1RB0LE_0LC1RB_1RD0RC_1RE1RE_1LF0LG_1LA1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LB_1LD0LC_1LE1LE_1RF0RG_1RA1RF_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6897_21 : ~halts (TM_from_str "1RB0LE_0RC0LC_0LD0RD_1LE0LG_1RA0RF_1RA1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_0RD0LD_1RE0RG_1LA0LF_1LA1RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6897_22 : ~halts (TM_from_str "1RB0LE_0RC0LC_0LD0RD_1LE1LG_0RF1LC_0LG0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_0RD0LD_1RE1RG_0LF1RC_0RG0LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6897_23 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0LD_0LE1RA_1RF1LC_1RE1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0RD_0RE1LA_1LF1RC_1LE1LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6897_24 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RB_1RE---_1LF1LE_1LA1RF_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1LB_1LE---_1RF1RE_1RA1LF_0LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
