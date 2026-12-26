(* CTL7D_2104.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2104) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2104_00 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0LG_1RE0RC_1LF0RA_1RC0LC_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1LD0RG_1LE0LC_1RF0LA_1LC0RC_1RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2104_01 : ~halts (TM_from_str "1RB0LA_0LC0RD_---1LA_0RE1RC_1RF1LE_1RG0RE_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LD_---1RA_0LE1LC_1LF1RE_1LG0LE_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2104_02 : ~halts (TM_from_str "1RB0LA_0LC1RE_---1LD_1LA1LB_1RD0RF_1RE0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LE_---1RD_1RA1RB_1LD0LF_1LE0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2104_03 : ~halts (TM_from_str "1RB0LA_0RC0RA_0LD0RD_1RE1LF_1LD---_1RB0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_0RD0LD_1LE1RF_1RD---_1LB0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2104_04 : ~halts (TM_from_str "1RB0LA_0RC0RA_0LD1RE_1LE1LG_1RF0LF_1LA0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_0RD1LE_1RE1RG_1LF0RF_1RA0RC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2104_05 : ~halts (TM_from_str "1RB0LA_0RC1LA_1LD0RG_1RE0LD_0LC1RF_0RE1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RA_1RD0LG_1LE0RD_0RC1LF_0LE1LA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2104_06 : ~halts (TM_from_str "1RB0LA_0RC1LA_1RD0LE_1RE0RG_0LF0RB_1LC1RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RA_1LD0RE_1LE0LG_0RF0LB_1RC1LF_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2104_07 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1LG_1RE1LF_1RF0RG_1LA1RF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD1RG_1LE1RF_1LF0LG_1RA1LF_1LC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2104_08 : ~halts (TM_from_str "1RB0LA_1RC0LA_0RD1LG_1RE1LF_1RF0RB_1LC1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RA_0LD1RG_1LE1RF_1LF0LB_1RC1LF_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2104_09 : ~halts (TM_from_str "1RB0LA_1RC0RB_1LD1RF_---0LE_1LC1LA_0RB1RG_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LB_1RD1LF_---0RE_1RC1RA_0LB1LG_0RA1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2104_10 : ~halts (TM_from_str "1RB0LA_1RC1LE_1LD0RF_0RB0LE_1LB0LC_0RG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RE_1RD0LF_0LB0RE_1RB0RC_0LG0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2104_11 : ~halts (TM_from_str "1RB0LA_1RC1LF_1LD0RD_1RG1LE_1RG0RB_1RB0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_1RD0LD_1LG1RE_1LG0LB_1LB0RB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2104_12 : ~halts (TM_from_str "1RB0LA_1RC1RC_1LD1RF_1RC1LE_1LB0LD_0RG0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LC_1RD1LF_1LC1RE_1RB0RD_0LG0LA_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2104_13 : ~halts (TM_from_str "1RB0LA_1RC1RE_1LD1RG_1LF0RE_---1LC_0LG0LF_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_1RD1LG_1RF0LE_---1RC_0RG0RF_1LF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2104_14 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RD1LC_0RE1RA_1RG0RF_0RC1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LD1RC_0LE1LA_1LG0LF_0LC1LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2104_15 : ~halts (TM_from_str "1RB0LB_0LC1LC_1LD1LB_0RE0LA_0RG1RF_0RD1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RC_1RD1RB_0LE0RA_0LG1LF_0LD1LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2104_16 : ~halts (TM_from_str "1RB0LB_0LC1RA_---1LD_1LE0RF_1LA1LF_0RA1RG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LA_---1RD_1RE0LF_1RA1RF_0LA1LG_0LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2104_17 : ~halts (TM_from_str "1RB0LB_0RC0LA_0LD---_1LE0LE_1RF1RE_1LA0RG_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_0RD---_1RE0RE_1LF1LE_1RA0LG_1LD0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2104_18 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RF_1LE0LE_0LA0LD_1LG---_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LG_1RD1LF_1RE0RE_0RA0RD_1RG---_1LB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2104_19 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RE_1LE0LG_0LA0LF_0RD1LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LE_1RE0RG_0RA0RF_0LD1RF_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2104_20 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0LD_0RE0RG_1RF1RA_0RC1RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1RC_0LA0RD_0LE0LG_1LF1LA_0LC1LD_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2104_21 : ~halts (TM_from_str "1RB0LB_1LC---_1RG1LD_0RE0RC_1LF0LE_1RD0RA_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC---_1LG1RD_0LE0LC_1RF0RE_1LD0LA_1RA1LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2104_22 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RD1RC_1LA0RE_1RF1RG_1LC0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_1LD1LC_1RA0LE_1LF1LG_1RC0RC_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2104_23 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RG1RA_1RE---_0RF0LE_0RC0LE_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1LG1LA_1LE---_0LF0RE_0LC0RE_1RA0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2104_24 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA0LD_1LA1LC_1RF---_0RC1RG_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0RA0RD_1RA1RC_1LF---_0LC1LG_0RB1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
