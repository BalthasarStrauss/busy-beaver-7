(* CTL7D_465.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 465) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_465_00 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RA_0RE1LD_---1LA_0LB0LG_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LA_0LE1RD_---1RA_0RB0RG_0RD1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_465_01 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RA_1RE1LD_---1RA_0LB0LG_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LA_1LE1RD_---1LA_0RB0RG_0RD1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_465_02 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RA_1RF1LE_---1LC_1LG1LF_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LA_1LF1RE_---1RC_1RG1RF_1LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_465_03 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RG_---1LE_1RD1LA_1LG0LE_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LG_---1RE_1LD1RA_1RG0RE_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_465_04 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0LD_0RE0RB_1LF---_0LG1LA_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1LD0RD_0LE0LB_1RF---_0RG1RA_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_465_05 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RG_0RE---_1LF1RD_1LB0LE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1LD0LG_0LE---_1RF1LD_1RB0RE_0LA0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_465_06 : ~halts (TM_from_str "1RB0LF_1RC1RB_0LD0RD_1RE1LD_---1RF_1LA0LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_0RD0LD_1LE1RD_---1LF_1RA0RG_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_465_07 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RA_1LB1LE_---1LA_1RB1LG_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LA_1RB1RE_---1RA_1LB1RG_0RD1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_465_08 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RB_0LG0LE_1LA0LB_1RE0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LB_0RG0RE_1RA0RB_1LE0RD_---0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_465_09 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD1RF_1LE0LD_1LB1LG_1RE0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD1LF_1RE0RD_1RB1RG_1LE0LC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_465_10 : ~halts (TM_from_str "1RB0LF_1RC1RB_1RD0RA_1RE0LB_1LF1LE_---1LG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1LD0LA_1LE0RB_1RF1RE_---1RG_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_465_11 : ~halts (TM_from_str "1RB0LF_1RC1RC_0RD1RG_1LE1LF_0LA1LE_---0LD_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_0LD1LG_1RE1RF_0RA1RE_---0RD_1LE1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_465_12 : ~halts (TM_from_str "1RB0LF_1RC1RC_1LD0LE_1RE1RD_1LF0RG_1RE0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_1RD0RE_1LE1LD_1RF0LG_1LE0RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_465_13 : ~halts (TM_from_str "1RB0LF_1RC1RC_1LD0LG_1LE1LD_0RA0LC_1RE0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_1RD0RG_1RE1RD_0LA0RC_1LE0LA_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_465_14 : ~halts (TM_from_str "1RB0LF_1RC1RC_1LD0LG_1LE1LD_0RA0LC_1RE1RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_1RD0RG_1RE1RD_0LA0RC_1LE1LE_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_465_15 : ~halts (TM_from_str "1RB0LF_1RC1RC_1LD1RA_1LG1LE_1LA0LB_1RD0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_1RD1LA_1RG1RE_1RA0RB_1LD0LB_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_465_16 : ~halts (TM_from_str "1RB0LF_1RC1RC_1LD1RD_0RB1LE_1LA0LC_1LE1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_1RD1LD_0LB1RE_1RA0RC_1RE1RG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_465_17 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LB---_0RE0RG_1LF1RA_0LG1LA_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RB---_0LE0LG_1RF1LA_0RG1RA_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_465_18 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD---_0LE0RE_1LF0LG_1LA0LA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD---_0RE0LE_1RF0RG_1RA0RA_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_465_19 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD---_0LG0RE_1LF1RB_1LA0LA_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD---_0RG0LE_1RF1LB_1RA0RA_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_465_20 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD---_0LG0RE_1LF1RB_1LA0LA_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD---_0RG0LE_1RF1LB_1RA0RA_1RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_465_21 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD---_1LD0RE_1LF0LG_1LA1RE_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD---_1RD0LE_1RF0RG_1RA1LE_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_465_22 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD---_1LF1RE_1RF0RA_1LG0RD_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD---_1RF1LE_1LF0LA_1RG0LD_1RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_465_23 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD---_1LG0RE_1LF0LG_1LA0LA_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD---_1RG0LE_1RF0RG_1RA0RA_0LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_465_24 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD0RG_1LF0LE_---1LD_0LA1LA_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD0LG_1RF0RE_---1RD_0RA1RA_0LA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
