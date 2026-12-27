(* CTL7D_5218.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5218) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5218_00 : ~halts (TM_from_str "1RB0RA_1LC0RC_0LD0LC_1RE0RF_1RF0RG_0LA0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_0RD0RC_1LE0LF_1LF0LG_0RA0LE_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5218_01 : ~halts (TM_from_str "1RB0RA_1LC0RC_0LD0LC_1RE1RB_1RF1RG_0LA0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_0RD0RC_1LE1LB_1LF1LG_0RA0LE_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5218_02 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_1LE1LE_0RF0LC_1LB0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_1LA1RD_1RE1RE_0LF0RC_1RB0LG_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5218_03 : ~halts (TM_from_str "1RB0RB_0LC0RE_---0LD_1RA1RE_1LF1RD_0LB1LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LE_---0RD_1LA1LE_1RF1LD_0RB1RG_1LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5218_04 : ~halts (TM_from_str "1RB0RB_0LC1RG_1LD1LC_0LE0LF_1LF---_1RB0LG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LG_1RD1RC_0RE0RF_1RF---_1LB0RG_1LA0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5218_05 : ~halts (TM_from_str "1RB0RB_0RC0RD_1LA---_1RE0RA_1LF0RG_0LG0LE_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LD_1RA---_1LE0LA_1RF0LG_0RG0RE_1RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5218_06 : ~halts (TM_from_str "1RB0RB_0RC0RD_1LA0LF_1RE0RA_1LF1RG_0LC0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LD_1RA0RF_1LE0LA_1RF1LG_0RC0RE_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5218_07 : ~halts (TM_from_str "1RB0RB_1LC0LB_1RD1LB_1RF0RE_1RA1LF_1RE0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RB_1LD1RB_1LF0LE_1LA1RF_1LE0LG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5218_08 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA0LD_1RE1LF_0RA0LD_0LA0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA0RD_1LE1RF_0LA0RD_0RA0RG_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5218_09 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LD1RA_0LE0LB_1RA0LG_1LB0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RD1LA_0RE0RB_1LA0RG_1RB0LA_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5218_10 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0LD_0LC0LG_1RB0LB_0RB1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RE0RD_0RC0RG_1LB0RB_0LB1RA_0RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5218_11 : ~halts (TM_from_str "1RB0RB_1RC0LE_1LC1LD_1LF1RA_1LB0RA_0LA0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_1RC1RD_1RF1LA_1RB0LA_0RA0RG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5218_12 : ~halts (TM_from_str "1RB0RB_1RC1LE_1RD1LG_0LB0RF_0LB1LB_0RG0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_1LD1RG_0RB0LF_0RB1RB_0LG0LA_---1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5218_13 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1LE_0LE0LC_1RF0RD_1RA1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LG_1RD1RE_0RE0RC_1LF0LD_1LA1LE_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5218_14 : ~halts (TM_from_str "1RB0RC_0LC0LG_0RD0LC_1RE---_1LF0RA_1LB1LE_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RG_0LD0RC_1LE---_1RF0LA_1RB1RE_0RE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5218_15 : ~halts (TM_from_str "1RB0RC_1LC0LE_0LD1LC_1RE0LB_0RA1LF_1LB0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_0RD1RC_1LE0RB_0LA1RF_1RB0RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5218_16 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LG_1LA1LB_1LC1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RG_1RA1RB_1RC1LA_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5218_17 : ~halts (TM_from_str "1RB0RC_1LC1RD_0RC1LD_0RE0LG_---1RF_1LC1RA_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_0LC1RD_0LE0RG_---1LF_1RC1LA_1RB1RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5218_18 : ~halts (TM_from_str "1RB0RC_1RC0LB_1RD1RC_1LE0RF_0LF1LE_1RG1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RB_1LD1LC_1RE0LF_0RF1RE_1LG1LA_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5218_19 : ~halts (TM_from_str "1RB0RC_1RC0LE_1LD0RA_1LE0LD_0LF1LG_1LA---_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RE_1RD0LA_1RE0RD_0RF1RG_1RA---_1LA0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5218_20 : ~halts (TM_from_str "1RB0RD_0LC0LC_0RD1RD_1LE0LB_1RF1LD_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RC_0LD1LD_1RE0RB_1LF1RD_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5218_21 : ~halts (TM_from_str "1RB0RD_0LC0LG_1LD1LB_1LE0RF_0RF---_1RA1RF_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RG_1RD1RB_1RE0LF_0LF---_1LA1LF_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5218_22 : ~halts (TM_from_str "1RB0RD_0RC0RE_1LD0RA_1LE0LC_1RC1LF_0LG---_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LE_1RD0LA_1RE0RC_1LC1RF_0RG---_0LB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5218_23 : ~halts (TM_from_str "1RB0RD_0RC1LE_0LD---_1LE0LB_1LF1LD_0RG0LA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RE_0RD---_1RE0RB_1RF1RD_0LG0RA_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5218_24 : ~halts (TM_from_str "1RB0RD_0RC1LE_0LD1LF_1LE0LB_1RC1LD_0RA1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RE_0RD1RF_1RE0RB_1LC1RD_0LA1LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
