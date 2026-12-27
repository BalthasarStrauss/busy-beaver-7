(* CTL7D_5156.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5156) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5156_00 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RA_1LB0LC_1LD1LG_1RF1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0LA_1RB0RC_1RD1RG_1LF1LG_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5156_01 : ~halts (TM_from_str "1RB1LF_0RC0LF_0RD0RB_1LD1LE_0LA---_1LG0RA_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RF_0LD0LB_1RD1RE_0RA---_1RG0LA_0RB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5156_02 : ~halts (TM_from_str "1RB1LF_0RC0LF_0RD0RB_1LD1LE_0LA---_1LG0RB_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RF_0LD0LB_1RD1RE_0RA---_1RG0LB_0RB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5156_03 : ~halts (TM_from_str "1RB1LF_1LB1RC_0LC0RD_1RE1LF_0RB0RE_1LG---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_0RC0LD_1LE1RF_0LB0LE_1RG---_1RA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5156_04 : ~halts (TM_from_str "1RB1LF_1LC0LB_1LE1LD_0LB1RF_0RA0RF_1RA0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RB_1RE1RD_0RB1LF_0LA0LF_1LA0LG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5156_05 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RE0LD_1LE0LC_1RA---_1RB1LG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0LE0RD_1RE0RC_1LA---_1LB1RG_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5156_06 : ~halts (TM_from_str "1RB1LF_1LC1LD_1RE1LA_1RF0RE_1RA1RD_1LB1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RD_1LE1RA_1LF0LE_1LA1LD_1RB1LG_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5156_07 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD0RA_1LB0LD_1LA1RA_0LG1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD0LA_1RB0RD_1RA1LA_0RG1LF_---0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5156_08 : ~halts (TM_from_str "1RB1LF_1RC0RD_0LD0RE_0LA1LD_1RD1RA_---0LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_0RD0LE_0RA1RD_1LD1LA_---0RG_1LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5156_09 : ~halts (TM_from_str "1RB1LF_1RC1LC_0RD0RG_1RE0RF_1LA1LA_1LA0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RC_0LD0LG_1LE0LF_1RA1RA_1RA0RE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5156_10 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LD1LA_1RG1RE_---0LC_1LC0RA_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_1RD1RA_1LG1LE_---0RC_1RC0LA_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5156_11 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD0LA_1RE0RC_0LB1RF_1LG1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1LD0RA_1LE0LC_0RB1LF_1RG1RC_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5156_12 : ~halts (TM_from_str "1RB1LG_0LC0RD_---1LA_0RE1RF_1RF0LA_1RA0RC_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LD_---1RA_0LE1LF_1LF0RA_1LA0LC_0RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5156_13 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RA1LA_---1RE_0LF0RE_0RB0LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RD_1LA1RA_---1LE_0RF0LE_0LB0RG_1RB0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5156_14 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD0RF_0LE0LB_0RA0LC_0LA1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD0LF_0RE0RB_0LA0RC_0RA1LE_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5156_15 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD0LF_1RE0LE_1LF0RA_1LA0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD0RF_1LE0RE_1RF0LA_1RA0RF_1LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5156_16 : ~halts (TM_from_str "1RB1LG_0RC0RD_0LD1RA_0RE0LG_1RF---_1LC0LC_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_0RD1LA_0LE0RG_1LF---_1RC0RC_0RF1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5156_17 : ~halts (TM_from_str "1RB1LG_1LC0RD_0LE1LD_1LB1RF_1RA0LA_0LC0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_0RE1RD_1RB1LF_1LA0RA_0RC0LA_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5156_18 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RB0LD_1RA0RF_0LA0RC_1LE---_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0LB0RD_1LA0LF_0RA0LC_1RE---_0LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5156_19 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LB_0LA1RE_1RF1RB_---1RA_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RB_0RA1LE_1LF1LB_---1LA_1RC0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5156_20 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LF0LD_1RE1LC_0RB0RB_---1RA_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_1RF0RD_1LE1RC_0LB0LB_---1LA_1LE0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5156_21 : ~halts (TM_from_str "1RB1LG_1RC0RF_1RD0LA_1RE0RC_0RF1RB_1LG---_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1LD0RA_1LE0LC_0LF1LB_1RG---_0RB1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5156_22 : ~halts (TM_from_str "1RB1RA_0LC0RA_1LE1LD_0RE1LG_1LF0LE_1RA1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_1RE1RD_0LE1RG_1RF0RE_1LA1RG_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5156_23 : ~halts (TM_from_str "1RB1RA_0LC1LF_1LA1LD_1LE0LE_1RF0LC_1LC1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RF_1RA1RD_1RE0RE_1LF0RC_1RC1LG_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5156_24 : ~halts (TM_from_str "1RB1RA_0LC1RF_0LE1LD_1LC0LC_1LA0RG_0LF0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LF_0RE1RD_1RC0RC_1RA0LG_0RF0LB_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
