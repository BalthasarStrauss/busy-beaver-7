(* CTL7D_6465.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6465) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6465_00 : ~halts (TM_from_str "1RB---_0RC0LC_0LD0RF_1LE0RG_1LC0LA_0RB1RG_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0RD0LF_1RE0LG_1RC0RA_0LB1LG_0LB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6465_01 : ~halts (TM_from_str "1RB---_0RC0LD_0RD1RC_1LA1RE_1LE1LF_1LG0LB_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_0LD1LC_1RA1LE_1RE1RF_1RG0RB_1RB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6465_02 : ~halts (TM_from_str "1RB---_0RC0LE_0LD0RA_1LB1LG_1LF0RE_1RC0LC_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0RD0LA_1RB1RG_1RF0LE_1LC0RC_0LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6465_03 : ~halts (TM_from_str "1RB---_0RC0LG_0RD1LE_1LE1RF_0LB0LE_0RD0RA_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD1RE_1RE1LF_0RB0RE_0LD0LA_1LD0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6465_04 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0LF_1LE1LA_0LE1RC_1LF0LG_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0RF_1RE1RA_0RE1LC_1RF0RG_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6465_05 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RB_0LD1RA_0RC1LF_0LG0LC_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LB_0RD1LA_0LC1RF_0RG0RC_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6465_06 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RA_1LE0LC_0LF0LB_0RB1LG_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0RD0LA_1RE0RC_0RF0RB_0LB1RG_0RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6465_07 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RF_1LE0RF_0LG0LA_0RB0LD_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LF_1RE0LF_0RG0RA_0LB0RD_1RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6465_08 : ~halts (TM_from_str "1RB---_1LC0LF_0RD1LB_0RE1RD_0LB1RG_0LG0LC_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LD1RB_0LE1LD_0RB1LG_0RG0RC_1LC0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6465_09 : ~halts (TM_from_str "1RB---_1LC0LG_0RF1RD_0LE1LE_0RB1LB_0RA1RF_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0LF1LD_0RE1RE_0LB1RB_0LA1LF_0LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6465_10 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LF_1LE0RD_0LE1RA_1LB0RC_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1RF_1RE0LD_0RE1LA_1RB0LC_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6465_11 : ~halts (TM_from_str "1RB0LB_0LC0RF_---0RD_1RE1RD_1LF1LC_0LA0LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_---0LD_1LE1LD_1RF1RC_0RA0RG_0LE0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6465_12 : ~halts (TM_from_str "1RB0LB_1LC0RA_1LE1RD_0RB1RD_1LA1LF_---0LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LA_1RE1LD_0LB1LD_1RA1RF_---0RG_0RB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6465_13 : ~halts (TM_from_str "1RB0LB_1LC1LE_0RF1LD_0LE0LG_0LC1LB_0RA1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_0LF1RD_0RE0RG_0RC1RB_0LA1LF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6465_14 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0LE_1LE0LG_0RB1RF_---1LD_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0RE_1RE0RG_0LB1LF_---1RD_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6465_15 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE0LG_0RC0LF_1LA---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LA_1RE0RG_0LC0RF_1RA---_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6465_16 : ~halts (TM_from_str "1RB0LC_0RC1LE_0LD0RA_1LB0LF_0RD1RC_1LA0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RE_0RD0LA_1RB0RF_0LD1LC_1RA0RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6465_17 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0RG_0RD1RE_1LF1RC_---1LB_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD0LG_0LD1LE_1RF1LC_---1RB_1RE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6465_18 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RG1LD_1LE1LA_0LF0RB_0RC---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0LG1RD_1RE1RA_0RF0LB_0LC---_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6465_19 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RF0LD_0RD1LA_0LF1RG_0RB1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1LF0RD_0LD1RA_0RF1LG_0LB1LA_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6465_20 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD---_0RD1RE_1LF1RG_1LF1LG_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_0RD---_0LD1LE_1RF1LG_1RF1RG_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6465_21 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD0RG_1LE0RG_---1LF_1LA1RG_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD0LG_1RE0LG_---1RF_1RA1LG_0RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6465_22 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LF0RA_1LE0LG_1LB0RC_1LA---_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_1RF0LA_1RE0RG_1RB0LC_1RA---_0LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6465_23 : ~halts (TM_from_str "1RB0LE_0RC1LB_0LD1RF_1LE---_0LF0RE_0RB1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RB_0RD1LF_1RE---_0RF0LE_0LB1RG_0RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6465_24 : ~halts (TM_from_str "1RB0LF_0LC1RC_0RE1LD_1LA0RB_1LF1RD_0LG---_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LC_0LE1RD_1RA0LB_1RF1LD_0RG---_0LG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
