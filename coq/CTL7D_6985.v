(* CTL7D_6985.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6985) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6985_00 : ~halts (TM_from_str "1RB0RC_1RC1LA_1LD0RG_---0LE_0LE1LF_0LA0LF_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RA_1RD0LG_---0RE_0RE1RF_0RA0RF_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6985_01 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RD0LD_1LB0LE_1RF1LE_1RA0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_0LD0RD_1RB0RE_1LF1RE_1LA0LA_---0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6985_02 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RA0LD_1RE0LB_1RF---_1LC0RG_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RA_1LA0RD_1LE0RB_1LF---_1RC0LG_1LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6985_03 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0RF_1LC1LA_0LG1LB_---0RG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RD0LF_1RC1RA_0RG1RB_---0LG_0LD0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6985_04 : ~halts (TM_from_str "1RB0RF_1LB1LC_0LD1LG_1RE0RA_1LE1RD_1RE0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_0RD1RG_1LE0LA_1RE1LD_1LE0LD_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6985_05 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD1RA_1RB0LE_---1RC_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD1LA_1LB0RE_---1LC_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6985_06 : ~halts (TM_from_str "1RB0RF_1LC0LA_0RE0LD_0LC1LG_1LB1RB_1RA0RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_0LE0RD_0RC1RG_1RB1LB_1LA0LC_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6985_07 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD1RE_1LE---_1LF0LG_1RA0LE_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD1LE_1RE---_1RF0RG_1LA0RE_0LD1RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6985_08 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD0LE_1LE0LC_0RD1LF_1RA1RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1LD0RE_1RE0RC_0LD1RF_1LA1LD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6985_09 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD1LF_1LE0LB_1RA0LC_0LE0RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1LD1RF_1RE0RB_1LA0RC_0RE0LD_0LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6985_10 : ~halts (TM_from_str "1RB0RG_0LC0LA_---1LD_1LE1LD_1RF0LB_0RG1RF_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RA_---1RD_1RE1RD_1LF0RB_0LG1LF_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6985_11 : ~halts (TM_from_str "1RB0RG_0LC1LA_---1LD_1LE1LD_1RF0LB_0RG1RF_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RA_---1RD_1RE1RD_1LF0RB_0LG1LF_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6985_12 : ~halts (TM_from_str "1RB0RG_0LC1LA_1LD1LC_1RE0LB_1LG1RF_---1RE_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RA_1RD1RC_1LE0RB_1RG1LF_---1LE_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6985_13 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RD0RB_1LE1RF_0LB0LD_0RA1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_1LD0LB_1RE1LF_0RB0RD_0LA1LB_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6985_14 : ~halts (TM_from_str "1RB0RG_1RC1RA_0LD1RE_0RF0LC_1RF1RE_1LF1LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_0RD1LE_0LF0RC_1LF1LE_1RF1RB_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6985_15 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD1LD_0LE1LD_0RA0LD_1RG0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_1RD1RD_0RE1RD_0LA0RD_1LG0LE_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6985_16 : ~halts (TM_from_str "1RB1LB_1LC0LE_0RD0LB_1LA1RD_1RF1LF_1LC0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RE_0LD0RB_1RA1LD_1LF1RF_1RC0LG_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6985_17 : ~halts (TM_from_str "1RB1LC_0LC1LE_0LD1LB_0LE0RG_1RE0RF_0RA1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RE_0RD1RB_0RE0LG_1LE0LF_0LA1LD_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6985_18 : ~halts (TM_from_str "1RB1LC_0LC1RG_0RG1LD_0LE---_0LF0RG_1LA1RG_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LG_0LG1RD_0RE---_0RF0LG_1RA1LG_1RB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6985_19 : ~halts (TM_from_str "1RB1LC_0RC1RC_1RD1RB_1RE0LE_1RF1LD_0LG---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LC_1LD1LB_1LE0RE_1LF1RD_0RG---_1RA1RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6985_20 : ~halts (TM_from_str "1RB1LD_0RC1RB_1RD0RF_0LE1LG_1LA1LE_1LD0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1LD0LF_0RE1RG_1RA1RE_1RD0RA_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6985_21 : ~halts (TM_from_str "1RB1LD_1LC0LB_1RD0LB_1RG0RE_1RA0RF_1RE1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RB_1LD0RB_1LG0LE_1LA0LF_1LE1LC_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6985_22 : ~halts (TM_from_str "1RB1LD_1LC1LB_1RA0LB_0RG1RE_0RA1RF_1LC1RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_1LA0RB_0LG1LE_0LA1LF_1RC1LD_---1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6985_23 : ~halts (TM_from_str "1RB1LD_1RC1LG_0RD0LD_0LE0RE_1LA0LF_1RG---_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RG_0LD0RD_0RE0LE_1RA0RF_1LG---_0RA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6985_24 : ~halts (TM_from_str "1RB1LD_1RC1LG_0RD1LG_0LE0RE_1LA0LF_1RG---_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RG_0LD1RG_0RE0LE_1RA0RF_1LG---_0RA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
