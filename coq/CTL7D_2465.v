(* CTL7D_2465.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2465) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2465_00 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1RE_0LB1LA_0RF0RG_---1LC_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD1LE_0RB1RA_0LF0LG_---1RC_0RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2465_01 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA1LF_1RE0LB_1RF0RG_0RA0LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA1RF_1LE0RB_1LF0LG_0LA0RC_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2465_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LE_1LC0LD_1RF0RA_0RG1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0RE_1RC0RD_1LF0LA_0LG1LC_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2465_03 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RF_0LG0LE_1RA1LD_1LA---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LF_0RG0RE_1LA1RD_1RA---_0LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2465_04 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD1RC_1LF1LE_1RC1LA_1LA1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD1LC_1RF1RE_1LC1RA_1RA1RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2465_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RB_1LE0LB_0LC0LG_0RA0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LB_1RE0RB_0RC0RG_0LA0LC_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2465_06 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RE_1RA0LA_0RF1RA_0LD0LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LE_1LA0RA_0LF1LA_0RD0RA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2465_07 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LF1LE_1RB0LA_---0LG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RF1RE_1LB0RA_---0RG_0RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2465_08 : ~halts (TM_from_str "1RB0LD_1RC1LD_0LB1RF_1LG1LE_1RF0LA_0RB1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RD_0RB1LF_1RG1RE_1LF0RA_0LB1LB_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2465_09 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RA_1RB0LB_1RF1LB_1RC0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LA_1LB0RB_1LF1RB_1LC0RG_---1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2465_10 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LC0RA_1LE1LF_1RC0RD_0LB1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_1RC0LA_1RE1RF_1LC0LD_0RB1RE_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2465_11 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1LB_1RE0LC_0RC0RF_1RE1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RD1RB_1LE0RC_0LC0LF_1LE1LG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2465_12 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RA_1RB1LE_0LF1LA_1LB0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LA_1LB1RE_0RF1RA_1RB0RG_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2465_13 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_1RE0LA_1RB0LB_1RE0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LF_1LE0RA_1LB0RB_1LE0LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2465_14 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0RF_1RE0LA_1RB0LB_1RE1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0LF_1LE0RA_1LB0RB_1LE1LE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2465_15 : ~halts (TM_from_str "1RB0LE_0LC---_1RD1LC_1RF1LA_0RB0LD_1LC0LG_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1LD1RC_1LF1RA_0LB0RD_1RC0RG_1LD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2465_16 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LE1RD_0RC---_1LA0LA_1LF0RG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_1RE1LD_0LC---_1RA0RA_1RF0LG_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2465_17 : ~halts (TM_from_str "1RB0LE_0LC1RG_0RA1LD_1LE1LC_1RC1LF_---0LA_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_0LA1RD_1RE1RC_1LC1RF_---0RA_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2465_18 : ~halts (TM_from_str "1RB0LE_0RC---_1LC0RD_0LD1RE_1RF1LE_0RG0LA_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RC0LD_0RD1LE_1LF1RE_0LG0RA_0RA0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2465_19 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RG_0LA0RA_1RF1LE_0RD0LA_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LG_0RA0LA_1LF1RE_0LD0RA_1RE1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2465_20 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RG_1RA1RC_1LF1LE_1LG0LE_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LG_1LA1LC_1RF1RE_1RG0RE_0RA1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2465_21 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RF_1LA0LA_1RC0LA_0RG0RE_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LF_1RA0RA_1LC0RA_0LG0LE_0RG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2465_22 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RF_0RE0RB_1LF1LG_0LA0RA_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LF_0LE0LB_1RF1RG_0RA0LA_0RE0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2465_23 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LD1LF_1RB0RE_0RF1LC_1RG---_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RA_1RD1RF_1LB0LE_0LF1RC_1LG---_0LD1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2465_24 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD0RD_1LE0RB_0LF1LD_0LA1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD0LD_1RE0LB_0RF1RD_0RA1RG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
