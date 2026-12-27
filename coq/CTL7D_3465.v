(* CTL7D_3465.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3465) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3465_00 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RE_1LE1LG_0LA1LF_0LA0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LE_1RE1RG_0RA1RF_0RA0RD_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3465_01 : ~halts (TM_from_str "1RB0LB_0RC1LD_0LD1RF_1LE0RG_0LA0LD_0RG---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RD_0RD1LF_1RE0LG_0RA0RD_0LG---_0LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3465_02 : ~halts (TM_from_str "1RB0LB_0RC1RE_1LD1LC_1LA0LC_0RG1RF_---1RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LE_1RD1RC_1RA0RC_0LG1LF_---1LG_1RB1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3465_03 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD1LE_1LE0LE_1RF0LD_0RA0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LG_1LD1RE_1RE0RE_1LF0RD_0LA0LD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3465_04 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LC1LD_1LE---_0RF1LA_1RG0LE_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RC1RD_1RE---_0LF1RA_1LG0RE_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3465_05 : ~halts (TM_from_str "1RB0LB_1LC0LD_1LD1RC_1LF1LE_0RA1LB_1RG1RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RD_1RD1LC_1RF1RE_0LA1RB_1LG1LE_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3465_06 : ~halts (TM_from_str "1RB0LB_1LC0RB_1RD0LC_1LE1RA_---1LF_0LG0LE_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LB_1LD0RC_1RE1LA_---1RF_0RG0RE_1RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3465_07 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LC_1RE0RC_0RF1LD_0LC1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA0RC_1LE0LC_0LF1RD_0RC1LG_0LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3465_08 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LE1LD_1LB---_1LA0LC_0RA0RG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RE1RD_1RB---_1RA0RC_0LA0LG_1LB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3465_09 : ~halts (TM_from_str "1RB0LB_1LC1LA_1LE1RD_1RG1RC_0LF1LB_1RD0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1RE1LD_1LG1LC_0RF1RB_1LD0LC_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3465_10 : ~halts (TM_from_str "1RB0LB_1LC1RC_0RG0LD_1RE---_1LF1RF_0LG0RE_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LC_0LG0RD_1LE---_1RF1LF_0RG0LE_0LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3465_11 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RD0LC_1LD0RA_0RF1RG_1RA1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1LD0RC_1RD0LA_0LF1LG_1LA1LA_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3465_12 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1LD_1LE0RF_0LF---_1RG0LA_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1RD_1RE0LF_0RF---_1LG0RA_0RC0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3465_13 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0RF_1LE0RB_0RB1LB_0RG1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0LF_1RE0LB_0LB1RB_0LG1LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3465_14 : ~halts (TM_from_str "1RB0LB_1RC0LF_1RD---_1LE0RA_1LG0RB_0RD0LA_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_1LD---_1RE0LA_1RG0LB_0LD0RA_1RF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3465_15 : ~halts (TM_from_str "1RB0LB_1RC0LG_0RD1RF_0RE---_1LE0LA_1RG0LA_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_0LD1LF_0LE---_1RE0RA_1LG0RA_1LC1LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3465_16 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD0RF_---1LE_1RC1RB_1RB0RG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD0LF_---1RE_1LC1LB_1LB0LG_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3465_17 : ~halts (TM_from_str "1RB0LB_1RC1LD_0RD1RD_1LA0LE_1RF0RE_1RC1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_0LD1LD_1RA0RE_1LF0LE_1LC1LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3465_18 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD1RF_1RA0LE_1RB0LD_0LF0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_1RD1LF_1LA0RE_1LB0RD_0RF0LD_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3465_19 : ~halts (TM_from_str "1RB0LC_0LA1LE_1RD1LA_1LC0RE_1RD1RF_---0RG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RE_1LD1RA_1RC0LE_1LD1LF_---0LG_1LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3465_20 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LE1LA_0RC0RG_1LE1LF_---0LA_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LD_1RE1RA_0LC0LG_1RE1RF_---0RA_0LE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3465_21 : ~halts (TM_from_str "1RB0LC_0RC0LG_1RD0LF_1RE0RD_1LA1LG_1LF1LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RG_1LD0RF_1LE0LD_1RA1RG_1RF1RE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3465_22 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LE_1RC1LG_1RF1LA_1LC1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RE_1LC1RG_1LF1RA_1RC1LF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3465_23 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA1LC_1LA1RE_0RG1RF_0RG1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_1RA1RC_1RA1LE_0LG1LF_0LG1LD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3465_24 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LA_0RE0LA_1RF1RD_1LD0RG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RA_0LE0RA_1LF1LD_1RD0LG_0LA0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
