(* CTL7D_3584.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3584) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3584_00 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA0RD_1RC0LE_1LD0LF_1LE0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1LA0LD_1LC0RE_1RD0RF_1RE0LG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3584_01 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RF1LD_1RC1LE_0LD0LE_0RA1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1LF1RD_1LC1RE_0RD0RE_0LA1LG_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3584_02 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1RA_0LA1LB_1RF1RC_0RD1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD1LA_0RA1RB_1LF1LC_0LD1LG_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3584_03 : ~halts (TM_from_str "1RB0RE_1RC0LG_0LD0RF_---1LE_0LG0LA_1RA1RF_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_0RD0LF_---1RE_0RG0RA_1LA1LF_1RA1RD") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3584_04 : ~halts (TM_from_str "1RB0RE_1RC0RB_1LD0LF_0RA0LE_0LD1LA_---1LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LB_1RD0RF_0LA0RE_0RD1RA_---1RG_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3584_05 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB0RA_0LE0LC_1RF0RG_1RA0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_0RB0LA_0RE0RC_1LF0LG_1LA0LC_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3584_06 : ~halts (TM_from_str "1RB0RE_1RC1LD_1RD1LE_1LC0RB_1RG1LF_1RG0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_1LD1RE_1RC0LB_1LG1RF_1LG0RC_---1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3584_07 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD1LE_1LB0LC_1LC1RA_---1RG_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_1RD1RE_1RB0RC_1RC1LA_---1LG_1RC0LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3584_08 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD0RG_1RB1LE_0LF0LE_0RA1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_1RD0LG_1LB1RE_0RF0RE_0LA1RD_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3584_09 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1LC_1RB0RA_0LF1RE_1RG0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LE_1RD1RC_1LB0LA_0RF1LE_1LG0RA_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3584_10 : ~halts (TM_from_str "1RB0RF_0LC0RF_1RD1LC_1RE0LD_1RA1RG_1RC1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LF_1LD1RC_1LE0RD_1LA1LG_1LC1RA_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3584_11 : ~halts (TM_from_str "1RB0RF_0RC0LC_1LD1RA_0LE1LE_1RA1LD_---0RG_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RC_1RD1LA_0RE1RE_1LA1RD_---0LG_1RC0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3584_12 : ~halts (TM_from_str "1RB0RF_0RC0LC_1LD1RD_0LE0RB_1LF1LC_1RA1LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RC_1RD1LD_0RE0LB_1RF1RC_1LA1RG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3584_13 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD0RG_0LE0LD_1LF0RC_1RA0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD0LG_0RE0RD_1RF0LC_1LA0RC_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3584_14 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD1RD_1LE0LC_1RB0LD_0RD1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD1LD_1RE0RC_1LB0RD_0LD1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3584_15 : ~halts (TM_from_str "1RB0RF_0RC1RF_0RD1RG_1RE---_1LF1LA_1LB0LE_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LF_0LD1LG_1LE---_1RF1RA_1RB0RE_1LA0LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3584_16 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD0LC_0LE1RA_1LC1LE_0LD0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1LD0RC_0RE1LA_1RC1RE_0RD0LE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3584_17 : ~halts (TM_from_str "1RB0RF_1LC0LC_1LE1LD_1LC0LA_1LF0LG_1RA1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1RE1RD_1RC0RA_1RF0RG_1LA1LD_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3584_18 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD1LB_1LE1LG_1RF0LD_0RB0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD1RB_1RE1RG_1LF0RD_0LB0LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3584_19 : ~halts (TM_from_str "1RB0RF_1LC0RB_1LE1LD_0LC0LG_0RF1LC_1LB1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1RE1RD_0RC0RG_0LF1RC_1RB1LA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3584_20 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RA0LD_0LE1LG_1LC1LE_1LD0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LA0RD_0RE1RG_1RC1RE_1RD0LB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3584_21 : ~halts (TM_from_str "1RB0RF_1LC0RE_---0LD_1LA1LG_1RA0LG_1RA1RA_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_---0RD_1RA1RG_1LA0RG_1LA1LA_1RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3584_22 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RD1LB_---1RE_0LA0RA_1LG1LC_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1LD1RB_---1LE_0RA0LA_1RG1RC_0LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3584_23 : ~halts (TM_from_str "1RB0RF_1LC1LC_1LA1RD_0RG1LE_---0LF_1RD0LD_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_1RA1LD_0LG1RE_---0RF_1LD0RD_1RC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3584_24 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RE1RB_0LB1LB_0RF1RA_1RG1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_1LE1LB_0RB1RB_0LF1LA_1LG1LE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
