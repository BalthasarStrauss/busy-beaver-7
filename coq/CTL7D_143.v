(* CTL7D_143.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 143) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_143_00 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA0RF_1RE1LC_1LA0RC_0LA0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1RA0LF_1LE1RC_1RA0LC_0RA0RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_143_01 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA0RF_1RE1LE_1LA0RC_0LA0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1RA0LF_1LE1RE_1RA0LC_0RA0RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_143_02 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD0LA_0LD1LA_1RC1RA_0LG1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_1LD0RA_0RD1RA_1LC1LA_0RG1RA_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_143_03 : ~halts (TM_from_str "1RB1LF_0RC0RF_0RD0LF_1RE1RC_1RF0RB_1LC0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LF_0LD0RF_1LE1LC_1LF0LB_1RC0RG_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_143_04 : ~halts (TM_from_str "1RB1LF_0RC1LA_1LD1RG_1RE0LA_---1LD_0LB0RD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1RD1LG_1LE0RA_---1RD_0RB0LD_1LA0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_143_05 : ~halts (TM_from_str "1RB1LF_0RC1LD_0RD1RE_1LA1LB_1LD0RF_1LG0RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RD_0LD1LE_1RA1RB_1RD0LF_1RG0LC_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_143_06 : ~halts (TM_from_str "1RB1LF_0RC1LF_1RD0LE_0RE0RG_1LA0RB_1RE0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RF_1LD0RE_0LE0LG_1RA0LB_1LE0RA_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_143_07 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LD0RA_0LE1LA_1RB1LE_0LA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LA_1RD0LA_0RE1RA_1LB1RE_0RA0RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_143_08 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LD0RA_0LE1RG_1RB1LE_0LA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LA_1RD0LA_0RE1LG_1LB1RE_0RA0RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_143_09 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD0RA_1LE0RC_0LA0LD_1RD1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RD0LA_1RE0LC_0RA0RD_1LD1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_143_10 : ~halts (TM_from_str "1RB1LF_0RC1RE_0LC1LD_1LA0RB_1LC0RB_0LG0LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_0RC1RD_1RA0LB_1RC0LB_0RG0RD_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_143_11 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD0LA_0LB0RB_0RD0LA_1LG1LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD0RA_0RB0LB_0LD0RA_1RG1RB_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_143_12 : ~halts (TM_from_str "1RB1LF_0RC1RG_0LC1RD_1LE0LE_1RF0LD_1RA1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_0RC1LD_1RE0RE_1LF0RD_1LA1LB_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_143_13 : ~halts (TM_from_str "1RB1LF_0RC1RG_0LD1RA_0LE---_0LA1LE_0RC0RE_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_0RD1LA_0RE---_0RA1RE_0LC0LE_1LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_143_14 : ~halts (TM_from_str "1RB1LF_1LB1RC_1LE0RD_1LC0RA_0LA0LC_1RC1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_1RE0LD_1RC0LA_0RA0RC_1LC1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_143_15 : ~halts (TM_from_str "1RB1LF_1LC---_1LE1LD_0LE1LG_1RF0LC_1RA0RG_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1RE1RD_0RE1RG_1LF0RC_1LA0LG_1LE0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_143_16 : ~halts (TM_from_str "1RB1LF_1LC---_1LG1RD_0RC1RE_1LF0RF_0RG0RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1RG1LD_0LC1LE_1RF0LF_0LG0LA_0RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_143_17 : ~halts (TM_from_str "1RB1LF_1LC0LB_1LG1RD_0RE0LD_0RF---_1RC0RC_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RB_1RG1LD_0LE0RD_0LF---_1LC0LC_1LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_143_18 : ~halts (TM_from_str "1RB1LF_1LC0LC_0RA0LD_1LE0LF_1LC0LB_0RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RC_0LA0RD_1RE0RF_1RC0RB_0LG---_0LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_143_19 : ~halts (TM_from_str "1RB1LF_1LC0LC_1LF1LD_0RE1RD_0RB1RA_0LG1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RC_1RF1RD_0LE1LD_0LB1LA_0RG1RA_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_143_20 : ~halts (TM_from_str "1RB1LF_1LC0LF_0LD1LC_0RE0RA_0RA0RF_1RE0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RF_0RD1RC_0LE0LA_0LA0LF_1LE0RG_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_143_21 : ~halts (TM_from_str "1RB1LF_1LC0LF_1LD0LB_1RE1LG_1RA0RE_1LB1LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RF_1RD0RB_1LE1RG_1LA0LE_1RB1RD_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_143_22 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RE0LD_0RB0LA_0LG1RA_0LE0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1LE0RD_0LB0RA_0RG1LA_0RE0RC_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_143_23 : ~halts (TM_from_str "1RB1LF_1LC0RC_1LF0RD_1RE1LD_---1RC_1LD0LG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1RF0LD_1LE1RD_---1LC_1RD0RG_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_143_24 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RF0LD_1RE0LG_1RB0RA_1RE1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1LF0RD_1LE0RG_1LB0LA_1LE1RA_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
