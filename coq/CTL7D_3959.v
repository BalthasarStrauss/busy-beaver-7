(* CTL7D_3959.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3959) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3959_00 : ~halts (TM_from_str "1RB0RF_1LB0RC_1RA1LD_0LC0LE_1LC1LG_0RB0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB0LC_1LA1RD_0RC0RE_1RC1RG_0LB0RD_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3959_01 : ~halts (TM_from_str "1RB0RF_1LC---_0LA1LD_0LE0LD_1RE0RF_1LC1RG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RA1RD_0RE0RD_1LE0LF_1RC1LG_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3959_02 : ~halts (TM_from_str "1RB0RF_1LC---_0LB1LD_1LE1LF_1RD1LB_0LD1RG_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RB1RD_1RE1RF_1LD1RB_0RD1LG_1LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3959_03 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RD0LB_1RG1RE_1LE0RF_1LB1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1LD0RB_1LG1LE_1RE0LF_1RB1LD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3959_04 : ~halts (TM_from_str "1RB0RF_1LC0LD_0LB0LD_1LE1LF_1RA1LG_0RG---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_0RB0RD_1RE1RF_1LA1RG_0LG---_0LB0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3959_05 : ~halts (TM_from_str "1RB0RF_1LC0LF_1RB1LD_0LE0LC_1RA0LG_1RA1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1LB1RD_0RE0RC_1LA0RG_1LA1LE_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3959_06 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LG1LD_1LE0LB_1LA0LE_1RA0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RG1RD_1RE0RB_1RA0RE_1LA0RD_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3959_07 : ~halts (TM_from_str "1RB0RF_1LC0RC_1LD0LC_1RE0LC_1RB0RA_0RE0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1RD0RC_1LE0RC_1LB0LA_0LE0LG_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3959_08 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RA0LD_0LC1LE_1RE0LF_1RA0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LA0RD_0RC1RE_1LE0RF_1LA0LG_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3959_09 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RG1LD_1RE0LD_1RA0LE_---0RB_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LG1RD_1LE0RD_1LA0RE_---0LB_1LD0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3959_10 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LD1LB_1RA0LE_1LC1LG_1RA0LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_0RD1RB_1LA0RE_1RC1RG_1LA0RD_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3959_11 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RA1LA_1RC1RE_0LF---_0RC0LG_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LA1RA_1LC1LE_0RF---_0LC0RG_1RF0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3959_12 : ~halts (TM_from_str "1RB0RF_1LC0RE_---0LD_1RA0LG_0RF1RA_0LD1LD_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_---0RD_1LA0RG_0LF1LA_0RD1RD_1RF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3959_13 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD1LB_1LE1LF_1RA0LG_1RB0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_0RD1RB_1RE1RF_1LA0RG_1LB0RD_0RB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3959_14 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD1LB_1LA0LC_0RF1RA_1RG1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD1RB_1RA0RC_0LF1LA_1LG1LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3959_15 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD0LC_1RD1LE_---0LA_1LA0LD_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0RD0RC_1LD1RE_---0RA_1RA0RD_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3959_16 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD1LC_1RE0LE_0LC1RF_1LB1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RD1RC_1LE0RE_0RC1LF_1RB1LA_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3959_17 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LE1LD_0LC1LA_1RF---_1LB1RA_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RE1RD_0RC1RA_1LF---_1RB1LA_1RD0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3959_18 : ~halts (TM_from_str "1RB0RF_1LC1LD_0LE1RB_0LB1LB_1LF1RA_0RG1RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_0RE1LB_0RB1RB_1RF1LA_0LG1LE_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3959_19 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LD1LB_1RE0LC_---0RA_0LF0LG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_1RD1RB_1LE0RC_---0LA_0RF0RG_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3959_20 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LF1LD_1RE0LF_0RG0LF_0LE0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_1RF1RD_1LE0RF_0LG0RF_0RE0RC_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3959_21 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LG1LD_1RE0RG_---0RF_1RB1LA_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1RG1RD_1LE0LG_---0LF_1LB1RA_1LD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3959_22 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD0LC_0LE0LG_1RE0RF_1RA---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1RD0RC_0RE0RG_1LE0LF_1LA---_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3959_23 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD---_0LB0RG_1LF0RF_1LD0LF_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1LD---_0RB0LG_1RF0LF_1RD0RF_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3959_24 : ~halts (TM_from_str "1RB0RF_1RC0LG_1RD0LA_0RE1LB_1LB1RA_1RE---_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_1LD0RA_0LE1RB_1RB1LA_1LE---_0RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
