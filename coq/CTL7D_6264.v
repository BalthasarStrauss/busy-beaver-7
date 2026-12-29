(* CTL7D_6264.v — 19 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6264) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6264_00 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0RF_1RE0LA_0LA1RG_1LA0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1LD0LF_1LE0RA_0RA1LG_1RA0RD_1RA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6264_01 : ~halts (TM_from_str "1RB1LG_0RC1LA_1LD0RE_0LD1RC_0LF0RF_1RG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RA_1RD0LE_0RD1LC_0RF0LF_1LG---_0LB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6264_02 : ~halts (TM_from_str "1RB1LG_1LC0LF_0RD1LC_1LB0RE_1RD1RE_0LA0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_0LD1RC_1RB0LE_1LD1LE_0RA0RB_---1LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6264_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB1LD_0RE0LD_1LG1RF_0LB1LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB1RD_0LE0RD_1RG1LF_0RB1RF_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6264_04 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LD0LD_1LA1LC_1LF0RG_0LF0RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RD0RD_1RA1RC_1RF0LG_0RF0LB_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6264_05 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LD0LD_1LA1LC_1LF1RG_0LF0RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RD0RD_1RA1RC_1RF1LG_0RF0LB_---0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6264_06 : ~halts (TM_from_str "1RB1RA_1LC1LG_1LE0LD_1LB0LC_1RF1LC_1RA0RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_1RE0RD_1RB0RC_1LF1RC_1LA0LF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6264_07 : ~halts (TM_from_str "1RB1RB_1RC1RA_1LD1LC_0RE0LD_1RF0RG_1RA1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LA_1RD1RC_0LE0RD_1LF0LG_1LA1LE_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6264_08 : ~halts (TM_from_str "1RB1RC_1RC0RB_0RD0LF_0RE1LA_1LF0LA_1LG1LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LB_0LD0RF_0LE1RA_1RF0RA_1RG1RE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6264_09 : ~halts (TM_from_str "1RB1RD_0RC0LE_1RD0LF_1LB0RF_1LC0RA_0LB1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RE_1LD0RF_1RB0LF_1RC0LA_0RB1LG_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6264_10 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1LE0LA_0RF0RE_0RB0LG_1LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1RE0RA_0LF0LE_0LB0RG_1RG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6264_11 : ~halts (TM_from_str "1RB1RD_1LC0LA_1RD1LB_1RF1RE_---1RA_0RG0LB_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RA_1LD1RB_1LF1LE_---1LA_0LG0RB_1RB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6264_12 : ~halts (TM_from_str "1RB1RD_1LC0RC_1RD1LA_1LE0RG_---0LF_1LD0LA_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_1LD1RA_1RE0LG_---0RF_1RD0RA_1RF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6264_13 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LG0RA_1LE0RB_1LC0LF_1LE---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1RG0LA_1RE0LB_1RC0RF_1RE---_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6264_14 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RD0LC_1RA0RG_1RF0LG_0LE1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0LD0RC_1LA0LG_1LF0RG_0RE1RB_---1LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6264_15 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD1LA_1LF1RA_1RF0RE_1LC1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RC_1RD1RA_1RF1LA_1LF0LE_1RC1RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6264_16 : ~halts (TM_from_str "1RB1RF_0RC0LE_0LD---_1RE1LG_1LE1LA_1RD0LA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_0RD---_1LE1RG_1RE1RA_1LD0RA_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6264_17 : ~halts (TM_from_str "1RB1RF_1RC1LE_1RD0LB_1LB---_1LG0LA_1RE0RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1LD0RB_1RB---_1RG0RA_1LE0LG_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6264_18 : ~halts (TM_from_str "1RB1RF_1RC1RD_0LD---_1LE0RD_0LE1RA_0RG0RF_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_0RD---_1RE0LD_0RE1LA_0LG0LF_1RG1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
