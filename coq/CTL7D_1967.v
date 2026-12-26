(* CTL7D_1967.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1967) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1967_00 : ~halts (TM_from_str "1RB1RG_0LC1LE_1RE0LD_1LC0LC_1RF0RC_1LD0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RE_1LE0RD_1RC0RC_1LF0LC_1RD0LA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1967_01 : ~halts (TM_from_str "1RB1RG_0LC1LF_---1LD_0LE0LD_1RF1LB_1RF0RA_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RF_---1RD_0RE0RD_1LF1RB_1LF0LA_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1967_02 : ~halts (TM_from_str "1RB1RG_0LC1LF_1LE1LD_1LC1RF_1LF1LB_1RA0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RF_1RE1RD_1RC1LF_1RF1RB_1LA0LA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1967_03 : ~halts (TM_from_str "1RB1RG_0LC1LG_1LE0RD_1RC1LF_1LD0LB_1RA---_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RG_1RE0LD_1LC1RF_1RD0RB_1LA---_1LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1967_04 : ~halts (TM_from_str "1RB1RG_0LC1LG_1RC1LD_1LE1RF_1LB1LD_---0RA_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RG_1LC1RD_1RE1LF_1RB1RD_---0LA_0RE0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1967_05 : ~halts (TM_from_str "1RB1RG_0LC1RA_0LA0LD_0RE1LA_1RF---_1LB0RD_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LA_0RA0RD_0LE1RA_1LF---_1RB0LD_0LF0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1967_06 : ~halts (TM_from_str "1RB1RG_0LC1RA_1LD1LC_1RE0LF_0LD0RD_0RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LA_1RD1RC_1LE0RF_0RD0LD_0LA0RE_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1967_07 : ~halts (TM_from_str "1RB1RG_0LC1RB_0LD0RD_1LE0LE_0LF1LD_1RA1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LB_0RD0LD_1RE0RE_0RF1RD_1LA1RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1967_08 : ~halts (TM_from_str "1RB1RG_0LC1RC_1RA1LD_0LE1LG_0RF---_1LG0RC_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LC_1LA1RD_0RE1RG_0LF---_1RG0LC_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1967_09 : ~halts (TM_from_str "1RB1RG_0LC1RC_1RF0LD_1LE0RB_1RB0LA_0LF0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LC_1LF0RD_1RE0LB_1LB0RA_0RF0LA_1RC---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1967_10 : ~halts (TM_from_str "1RB1RG_0LC1RD_0RD1LC_0RF1LE_1LA0RE_1RA0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LD_0LD1RC_0LF1RE_1RA0LE_1LA0RF_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1967_11 : ~halts (TM_from_str "1RB1RG_0LC1RD_1LA1LC_0RF0RE_1RF1LC_0RA---_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LD_1RA1RC_0LF0LE_1LF1RC_0LA---_0RG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1967_12 : ~halts (TM_from_str "1RB1RG_0LC1RD_1LA1LC_0RG0RE_0RF0RC_0RC---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LD_1RA1RC_0LG0LE_0LF0LC_0LC---_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1967_13 : ~halts (TM_from_str "1RB1RG_0LC1RD_1LA1LC_0RG0RE_0RF0RC_1LB---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LD_1RA1RC_0LG0LE_0LF0LC_1RB---_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1967_14 : ~halts (TM_from_str "1RB1RG_0LC1RD_1LA1LC_0RG0RE_1RF0RC_0LC---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LD_1RA1RC_0LG0LE_1LF0LC_0RC---_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1967_15 : ~halts (TM_from_str "1RB1RG_0LC1RD_1LD1LC_1RE0LD_0LG0RF_---0RG_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LD_1RD1RC_1LE0RD_0RG0LF_---0LG_1LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1967_16 : ~halts (TM_from_str "1RB1RG_0LC1RD_1LD1LC_1RE0LD_1RB0RF_---0RG_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LD_1RD1RC_1LE0RD_1LB0LF_---0LG_1LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1967_17 : ~halts (TM_from_str "1RB1RG_0LC1RE_---0LD_1LE1LB_1RF0LG_1RB0RE_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LE_---0RD_1RE1RB_1LF0RG_1LB0LE_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1967_18 : ~halts (TM_from_str "1RB1RG_0LC1RE_1LA1LD_0LC0LA_1RF0LF_---0RA_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LE_1RA1RD_0RC0RA_1LF0RF_---0LA_1RC1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1967_19 : ~halts (TM_from_str "1RB1RG_0LC1RE_1LA1LD_0LC0LA_1RF1LE_---0RA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LE_1RA1RD_0RC0RA_1LF1RE_---0LA_1RC0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1967_20 : ~halts (TM_from_str "1RB1RG_0LC1RE_1RE0LD_1RA1LC_0LA0RF_1RD1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LE_1LE0RD_1LA1RC_0RA0LF_1LD1LC_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1967_21 : ~halts (TM_from_str "1RB1RG_0LC1RE_1RE0LD_1RA1LC_1LD0RF_1RD1RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LE_1LE0RD_1LA1RC_1RD0LF_1LD1LC_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1967_22 : ~halts (TM_from_str "1RB1RG_0LC1RE_1RF1LD_0LE1LC_1LC0RD_---1RA_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LE_1LF1RD_0RE1RC_1RC0LD_---1LA_0RB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1967_23 : ~halts (TM_from_str "1RB1RG_0LC1RE_1RF1LD_1LA1LD_0RF0RC_0RA---_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LE_1LF1RD_1RA1RD_0LF0LC_0LA---_0RG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1967_24 : ~halts (TM_from_str "1RB1RG_0LC1RF_0RA1LD_1LE0LD_0LC0RC_1RC1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LF_0LA1RD_1RE0RD_0RC0LC_1LC1LB_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
