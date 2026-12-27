(* CTL7D_3032.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3032) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3032_00 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LG_1LE1RB_1LF0LE_0LG1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD1RG_1RE1LB_1RF0RE_0RG1RF_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3032_01 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RF_0LE1LD_1RA0LG_1LD1RE_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1RD0LF_0RE1RD_1LA0RG_1RD1LE_1LF0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3032_02 : ~halts (TM_from_str "1RB---_1RC1LD_1RD0RF_1LE1RF_1LB0LE_1RG1LB_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1LD0LF_1RE1LF_1RB0RE_1LG1RB_1LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3032_03 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1RA_1LE1RG_0LF0LB_1LB0LE_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD1LA_1RE1LG_0RF0RB_1RB0RE_1LD0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3032_04 : ~halts (TM_from_str "1RB---_1RC1LF_1RD1RC_1LE1RG_1LB0LB_0LA0LE_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1LD1LC_1RE1LG_1RB0RB_0RA0RE_0LF0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3032_05 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1RA0LE_1LB0LD_1RG1RA_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LF_1LA0RE_1RB0RD_1LG1LA_0RF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3032_06 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0RG_1RB0LE_1LD1LF_0LC0LD_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0LG_1LB0RE_1RD1RF_0RC0RD_1LE1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3032_07 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0RB_1LE1RA_1RF0LE_1LG0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1LD0LB_1RE1LA_1LF0RE_1RG0LD_0RD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3032_08 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_1RF0LC_0RA0LD_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_1LF0RC_0LA0RD_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3032_09 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1LD_0RB0RF_1RD0RC_1RG0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LE_1RA1RD_0LB0LF_1LD0LC_1LG0RD_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3032_10 : ~halts (TM_from_str "1RB0LA_0RC---_0RD1RG_1LE0LD_0LF1LE_1RB0LE_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_0LD1LG_1RE0RD_0RF1RE_1LB0RE_0RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3032_11 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD0RA_1LE---_0LA1LF_0LG0LG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD0LA_1RE---_0RA1RF_0RG0RG_0LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3032_12 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_1RE---_1LA1LF_1LA0LE_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LE_1LE---_1RA1RF_1RA0RE_1LB0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3032_13 : ~halts (TM_from_str "1RB0LA_0RC1LC_0LD1RD_0RE0RA_1LF---_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RC_0RD1LD_0LE0LA_1RF---_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3032_14 : ~halts (TM_from_str "1RB0LA_0RC1RB_0RD1RG_1RE---_0LF1LF_1LA1LE_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_0LD1LG_1LE---_0RF1RF_1RA1RE_1RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3032_15 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RF0LD_1LA0LD_0RC---_1RG0LG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1LF0RD_1RA0RD_0LC---_1LG0RG_0LA0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3032_16 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RA1LD_1RE0LA_1RF0RF_0LC1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_1LA1RD_1LE0RA_1LF0LF_0RC1LE_---0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3032_17 : ~halts (TM_from_str "1RB0LA_1LC1RB_0LA0LD_1RE0LD_0RF0RG_0RB1RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LB_0RA0RD_1LE0RD_0LF0LG_0LB1LD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3032_18 : ~halts (TM_from_str "1RB0LA_1RC0RE_1LD1RF_0LE1LD_0RB0LG_---0RA_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_1RD1LF_0RE1RD_0LB0RG_---0LA_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3032_19 : ~halts (TM_from_str "1RB0LA_1RC1LD_1LD1RF_1RG0LE_1RB1LE_0LF0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RD_1RD1LF_1LG0RE_1LB1RE_0RF0LD_---0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3032_20 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD0RE_0RB0LE_1LC0LE_0LA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1RD0LE_0LB0RE_1RC0RE_0RA1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3032_21 : ~halts (TM_from_str "1RB0LB_0LC0RD_1RF1LD_1LE1RF_1LA0LB_0RG0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LD_1LF1RD_1RE1LF_1RA0RB_0LG0LE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3032_22 : ~halts (TM_from_str "1RB0LB_0RC1LA_1LD0LE_0LA---_1RE0RF_1RG0RD_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_1RD0RE_0RA---_1LE0LF_1LG0LD_0LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3032_23 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LB1RD_1LE0RF_0LA1LC_0RG1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RE_1RB1LD_1RE0LF_0RA1RC_0LG1LC_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3032_24 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RD1RC_1LA0RE_1RF1RG_1RC0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_1LD1LC_1RA0LE_1LF1LG_1LC0RC_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
