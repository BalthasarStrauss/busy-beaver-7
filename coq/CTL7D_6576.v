(* CTL7D_6576.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6576) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6576_00 : ~halts (TM_from_str "1RB0LG_1LB0LC_1LD0RE_1RE0LD_1LF0RC_0LC0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1RD0LE_1LE0RD_1RF0LC_0RC0RA_---0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6576_01 : ~halts (TM_from_str "1RB0LG_1LB0LC_1LD0RE_1RE0LD_1LF0RC_0LC0LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1RD0LE_1LE0RD_1RF0LC_0RC0RA_---1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6576_02 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LG1LD_0LE0RC_1LF0LA_1RA1LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1RG1RD_0RE0LC_1RF0RA_1LA1RB_---1RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6576_03 : ~halts (TM_from_str "1RB0RA_0RC---_1RD0LD_1LE1RE_0LG0LF_0LD1RG_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC---_1LD0RD_1RE1LE_0RG0RF_0RD1LG_0RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6576_04 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD1RA_0LF0LE_1LD0LD_1RG0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD1LA_0RF0RE_1RD0RD_1LG0LD_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6576_05 : ~halts (TM_from_str "1RB0RB_0RC0RE_1LD1LG_0RE---_0RG0LF_1LE0LF_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_1RD1RG_0LE---_0LG0RF_1RE0RF_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6576_06 : ~halts (TM_from_str "1RB0RB_1LB1RC_1RE1RD_1LA1RA_0LF---_1RD0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB1LC_1LE1LD_1RA1LA_0RF---_1LD0RG_1RF1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6576_07 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LA1LD_1LE0LC_0RF1RG_---1RE_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0RA1RD_1RE0RC_0LF1LG_---1LE_1LA1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6576_08 : ~halts (TM_from_str "1RB0RB_1RC1LG_1RD0RA_1RE---_1LE0LF_1LB0LF_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RG_1LD0LA_1LE---_1RE0RF_1RB0RF_1RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6576_09 : ~halts (TM_from_str "1RB0RC_0LC---_1RA1RD_0RE0RD_1LF1RF_0RG0LG_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1LA1LD_0LE0LD_1RF1LF_0LG0RG_1RC1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6576_10 : ~halts (TM_from_str "1RB0RC_0LC0LE_1RF1LD_1RE0LE_1LD0LA_1RG---_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RE_1LF1RD_1LE0RE_1RD0RA_1LG---_1LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6576_11 : ~halts (TM_from_str "1RB0RC_1LA1LD_0RE0LD_1LC1LG_1LA1RF_1RA---_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RD_0LE0RD_1RC1RG_1RA1LF_1LA---_0LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6576_12 : ~halts (TM_from_str "1RB0RD_0LC1LE_1LD1LB_1RA1LF_0LF1LA_1RG0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RE_1RD1RB_1LA1RF_0RF1RA_1LG0RC_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6576_13 : ~halts (TM_from_str "1RB0RD_0LC1RA_1LD1RC_1RF0LE_1LC1RG_---0RB_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LA_1RD1LC_1LF0RE_1RC1LG_---0LB_0LG0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6576_14 : ~halts (TM_from_str "1RB0RD_1LB1LC_0RA1RF_0LF0LE_1LD1RC_0RG0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB1RC_0LA1LF_0RF0RE_1RD1LC_0LG0RE_1LE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6576_15 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA0LB_0RC0LC_1RB0LF_0LG0RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1LA0RB_0LC0RC_1LB0RF_0RG0LC_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6576_16 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA1LB_1RF0RE_1RB1LC_0LG1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_1LA1RB_1LF0LE_1LB1RC_0RG1RB_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6576_17 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RA1LD_1RE0LB_1LE0RF_1RG1RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_1LA1RD_1LE0RB_1RE0LF_1LG1LC_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6576_18 : ~halts (TM_from_str "1RB0RE_0LB1RC_1RD0LE_0RE1RG_1LF0LA_0LG---_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB1LC_1LD0RE_0LE1LG_1RF0RA_0RG---_0LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6576_19 : ~halts (TM_from_str "1RB0RE_0LC---_1LD0LC_1LE1LF_1LF1LG_1RG0RC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_1RD0RC_1RE1RF_1RF1RG_1LG0LC_1LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6576_20 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RA0LD_0LB0LC_1RF1LD_1RG---_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1LA0RD_0RB0RC_1LF1RD_1LG---_1LC0LG") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6576_21 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RD0LC_1LE1RG_0LF0LD_0RC0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1LD0RC_1RE1LG_0RF0RD_0LC0RD_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6576_22 : ~halts (TM_from_str "1RB0RE_1LC1RA_---1LD_0RE0LF_1RA0RD_0LD1LG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_---1RD_0LE0RF_1LA0LD_0RD1RG_0RB0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6576_23 : ~halts (TM_from_str "1RB0RE_1RC0LG_0LD0RA_0LE1LE_1LB1LF_0LD---_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_0RD0LA_0RE1RE_1RB1RF_0RD---_0LC0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6576_24 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RA0RD_0LB0LE_1LD1RC_1RE1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0LA0LD_0RB0RE_1RD1LC_1LE1LG_0RB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
