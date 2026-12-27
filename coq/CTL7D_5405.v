(* CTL7D_5405.v — 18 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5405) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5405_00 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE0LC_1RF0RD_0LB0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RB_1LE0RC_1LF0LD_0RB0RA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5405_01 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE0LC_1RF0RD_1LA0RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RB_1LE0RC_1LF0LD_1RA0LE_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5405_02 : ~halts (TM_from_str "1RB1RG_1LC0RC_1LD0LD_1RE0LA_0RC1RF_1RA0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1RD0RD_1LE0RA_0LC1LF_1LA0LE_1LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5405_03 : ~halts (TM_from_str "1RB1RG_1LC0RG_0RF1RD_---0LE_1LC1LE_0RB1RA_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_0LF1LD_---0RE_1RC1RE_0LB1LA_1LC1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5405_04 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RE1LD_1RD0LE_0LB0RF_1RA---_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LE1RD_1LD0RE_0RB0LF_1LA---_0RC0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5405_05 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RD0LD_0RA0LG_1LF1LE_0RA0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1LD0RD_0LA0RG_1RF1RE_0LA0RB_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5405_06 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RD0LD_0RA1RD_1LF1LE_0RA0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1LD0RD_0LA1LD_1RF1RE_0LA0RB_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5405_07 : ~halts (TM_from_str "1RB1RG_1LC1LG_0LE1RD_1RB0RB_0LF1LC_0RD---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_0RE1LD_1LB0LB_0RF1RC_0LD---_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5405_08 : ~halts (TM_from_str "1RB1RG_1LC1RB_---0RD_1LF1RE_1RF0RC_1LA1LA_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_---0LD_1RF1LE_1LF0LC_1RA1RA_0RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5405_09 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RE0RD_1LA1RC_1LF0LD_1RD0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_1LE0LD_1RA1LC_1RF0RD_1LD0RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5405_10 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LD1LB_1RE0LG_0RF0RA_---1LD_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0RD1RB_1LE0RG_0LF0LA_---1RD_0LB1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5405_11 : ~halts (TM_from_str "1RB1RG_1LC1RE_0RA1RD_---0LE_0RC1LF_1LG1LC_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0LA1LD_---0RE_0LC1RF_1RG1RC_1LC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5405_12 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RF1LD_1LE0LE_1LC0RD_---1RA_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LF1RD_1RE0RE_1RC0LD_---1LA_0RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5405_13 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LE1LD_0LE0LB_0RA1LC_0LE1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RE1RD_0RE0RB_0LA1RC_0RE1LE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5405_14 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LE1LD_0LE0LB_0RA1LC_0RF1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RE1RD_0RE0RB_0LA1RC_0LF1LE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5405_15 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RB_1LE0LD_0LF0LC_1LA1RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LB_1RE0RD_0RF0RC_1RA1LC_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5405_16 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LA_1RE1LB_1LF0LF_1RA0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD0RA_1LE1RB_1RF0RF_1LA0RE_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5405_17 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD0LD_1RE0LC_0RA1RF_0RE0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD0RD_1LE0RC_0LA1LF_0LE0LB_1LE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
