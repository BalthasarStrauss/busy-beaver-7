(* CTL7D_6603.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6603) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6603_00 : ~halts (TM_from_str "1RB0LG_1LC0LF_0RD1LC_1LB0RE_1RD1RE_0LA0LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_0LD1RC_1RB0LE_1LD1LE_0RA0RB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6603_01 : ~halts (TM_from_str "1RB0LG_1LC0RC_1LF1LD_0RE0RB_---1RD_1LG0LC_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1RF1RD_0LE0LB_---1LD_1RG0RC_0LA1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6603_02 : ~halts (TM_from_str "1RB0LG_1RC1LA_0LD0RF_1RG0LE_1RD1LB_1RD---_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RA_0RD0LF_1LG0RE_1LD1RB_1LD---_1RE0LG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6603_03 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD1RC_1LE0RB_1RF0LC_---0RA_1RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_1RD1LC_1RE0LB_1LF0RC_---0LA_1LG1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6603_04 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD0LB_0LE1LC_1LF1LD_1RA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LE_1RD0RB_0RE1RC_1RF1RD_1LA0RG_---1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6603_05 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD1LG_0LE1LC_1LF1LD_1RA0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LE_1RD1RG_0RE1RC_1RF1RD_1LA0LC_0LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6603_06 : ~halts (TM_from_str "1RB0RA_1LC0LB_0RD0LB_0LA1RE_0RF---_1RG0RF_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RB_0LD0RB_0RA1LE_0LF---_1LG0LF_1LD0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6603_07 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD1RA_0LF0LE_1LD0LD_1RG1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD1LA_0RF0RE_1RD0RD_1LG1LG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6603_08 : ~halts (TM_from_str "1RB0RB_0LC0LE_1RD1LD_0RE0LG_1LG0RF_1RA---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RE_1LD1RD_0LE0RG_1RG0LF_1LA---_1RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6603_09 : ~halts (TM_from_str "1RB0RB_0RC0LA_1LD1RF_1LE1LG_0LA0LC_0RE0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RA_1RD1LF_1RE1RG_0RA0RC_0LE0LA_0RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6603_10 : ~halts (TM_from_str "1RB0RB_0RC1LC_0LD1RA_1LE1LF_0LF0LB_1RG1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RC_0RD1LA_1RE1RF_0RF0RB_1LG1RB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6603_11 : ~halts (TM_from_str "1RB0RB_1LC0RD_0LF1RD_1LG1RE_0LA0RB_1LG1LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_0RF1LD_1RG1LE_0RA0LB_1RG1RE_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6603_12 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RG0LD_1RE0LF_0RD---_1LG1LA_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LG0RD_1LE0RF_0LD---_1RG1RA_1RB1LA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6603_13 : ~halts (TM_from_str "1RB0RD_0LC0LG_0RD1LB_1RE0LA_1LD1RF_0RA---_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RG_0LD1RB_1LE0RA_1RD1LF_0LA---_0LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6603_14 : ~halts (TM_from_str "1RB0RD_0RC0RE_1LD1RF_0LE0LB_1RA0LF_0LE0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LE_1RD1LF_0RE0RB_1LA0RF_0RE0LG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6603_15 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LD0LG_0LE0LC_1LA0LF_0RB1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LF_1RD0RG_0RE0RC_1RA0RF_0LB1LF_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6603_16 : ~halts (TM_from_str "1RB0RD_1LC---_1LD0LD_1RE1LG_0RC0RF_1RA0RF_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RD0RD_1LE1RG_0LC0LF_1LA0LF_0RD0RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6603_17 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_0RC0LC_0LB1LF_1LG0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA0RB_0LC0RC_0RB1RF_1RG0LA_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6603_18 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1RG_1LA0LE_1LF0RB_1LC0LF_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1LD1LG_1RA0RE_1RF0LB_1RC0RF_0LE1RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6603_19 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LD---_1LE1RA_0LB1LF_1LG0RF_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_1RD---_1RE1LA_0RB1RF_1RG0LF_1RC0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6603_20 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LD1RA_0RF0LC_1LD0LB_---1RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_1RD1LA_0LF0RC_1RD0RB_---1LG_1LA0LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6603_21 : ~halts (TM_from_str "1RB0RD_1RC1RG_0RD1RF_1LE0LA_0LF---_0RB0LB_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_0LD1LF_1RE0RA_0RF---_0LB0RB_0RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6603_22 : ~halts (TM_from_str "1RB0RE_0LC0RF_1RE1LD_0LE1LD_1RA0LB_1RG1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1LE1RD_0RE1RD_1LA0RB_1LG1LA_1RE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6603_23 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LA1LD_0LE1LC_0RE1LB_1RG0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LF_1RA1RD_0RE1RC_0LE1RB_1LG0LB_---1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6603_24 : ~halts (TM_from_str "1RB0RE_0LC1RF_1RA0LD_1LC1LD_0RB0RD_0RG1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LF_1LA0RD_1RC1RD_0LB0LD_0LG1LB_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
