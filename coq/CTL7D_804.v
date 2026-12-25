(* CTL7D_804.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 804) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_804_00 : ~halts (TM_from_str "1RB0RG_1LC1RF_---1LD_0LE0LA_1LA0LB_1RE0LC_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_---1RD_0RE0RA_1RA0RB_1LE0RC_1LB1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_804_01 : ~halts (TM_from_str "1RB0RG_1LC1RF_---1LD_1LE1LG_1LF0LB_1LA0LE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_---1RD_1RE1RG_1RF0RB_1RA0RE_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_804_02 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LC_1RE1LG_1LB---_0RD0RA_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD0RC_1LE1RG_1RB---_0LD0LA_1RB1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_804_03 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0RD_1RA0LE_0RB1LD_1RB1RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD0LD_1LA0RE_0LB1RD_1LB1LC_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_804_04 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD1LD_1LE0LB_0RB0LC_0RA0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD1RD_1RE0RB_0LB0RC_0LA0RD_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_804_05 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD1RD_0LF1RE_0LE0RB_1RA0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD1LD_0RF1LE_0RE0LB_1LA0LC_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_804_06 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RB0LD_0LE1LB_1RC1RA_1RD0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0LB0RD_0RE1RB_1LC1LA_1LD0LE_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_804_07 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RE0LD_0LC0LB_0RB1RF_0RA1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0LE0RD_0RC0RB_0LB1LF_0LA1LE_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_804_08 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LA0RD_1LD1LE_0LC0LD_0RG1RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RA0LD_1RD1RE_0RC0RD_0LG1LB_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_804_09 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LB_0LE1RC_1LA---_1LF0LA_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD0RB_0RE1LC_1RA---_1RF0RA_1LA1LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_804_10 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LB_1RE0LC_1RC0RD_0RA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD0RB_1LE0RC_1LC0LD_0LA0RA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_804_11 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LB_1RE0LC_1RC0RD_0RA0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD0RB_1LE0RC_1LC0LD_0LA0RC_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_804_12 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LB_1RE0LC_1RC0RD_0RA0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD0RB_1LE0RC_1LC0LD_0LA0RD_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_804_13 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LB_1RE0LC_1RC0RD_0RA0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD0RB_1LE0RC_1LC0LD_0LA0LB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_804_14 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LB_1RE0LC_1RC0RD_0RA1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD0RB_1LE0RC_1LC0LD_0LA1RD_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_804_15 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LC_0LE0LF_1RE0RF_1RA0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD0RC_0RE0RF_1LE0LF_1LA0RD_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_804_16 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LC_1LE0LB_1RF---_1LD0RA_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD0RC_1RE0RB_1LF---_1RD0LA_1RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_804_17 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD1LC_0RE1RE_1RA0LE_---1LA_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD1RC_0LE1LE_1LA0RE_---1RA_1LD1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_804_18 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD1RD_0LE0LC_0RA0RB_0LG1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD1LD_0RE0RC_0LA0LB_0RG1LE_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_804_19 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RA0LD_0LE0LG_0RC0RG_0RG---_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LA0RD_0RE0RG_0LC0LG_0LG---_1LC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_804_20 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RB0LD_1RE0LE_1RB1LD_1RA0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LB0RD_1LE0RE_1LB1RD_1LA0LG_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_804_21 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LC_1LE---_0RA0LE_0RC1RA_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LD0RC_1RE---_0LA0RE_0LC1LA_0RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_804_22 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LC_1LE---_0RA0LE_0RC1RA_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LD0RC_1RE---_0LA0RE_0LC1LA_1RD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_804_23 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA0RA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_804_24 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA0LA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
