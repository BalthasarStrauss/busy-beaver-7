(* CTL7D_666.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 666) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_666_00 : ~halts (TM_from_str "1RB0LD_1RC1LG_0RD0RC_1LE0RB_0LF---_1LA0LC_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_0LD0LC_1RE0LB_0RF---_1RA0RC_0LF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_666_01 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_1RE0LA_1RB0LB_1RE1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LF_1LE0RA_1LB0RB_1LE1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_666_02 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD1RE_1RA0LA_0LE0RF_1RG---_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD1LE_1LA0RA_0RE0LF_1LG---_1RB1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_666_03 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LD0RA_0RE0LA_0LB1RF_1RG---_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_1RD0LA_0LE0RA_0RB1LF_1LG---_0LD0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_666_04 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LA1RA_1LE0RD_1LF0RG_1LC0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_0RA1LA_1RE0LD_1RF0LG_1RC0RE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_666_05 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0RA_1LE0RB_1LG0LF_1LE---_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0LA_1RE0LB_1RG0RF_1RE---_1RA1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_666_06 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LE0RG_1RF0LA_1RB1RD_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD---_1RE0LG_1LF0RA_1LB1LD_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_666_07 : ~halts (TM_from_str "1RB0LE_0LC---_1RD1LC_0RF1LA_0RB0LD_1LG1RD_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1LD1RC_0LF1RA_0LB0RD_1RG1LD_1LG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_666_08 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RD1LC_---1RA_0LF1LE_1RG1LF_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_1LD1RC_---1LA_0RF1RE_1LG1RF_0LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_666_09 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LA0RC_1RC0LA_1LF0LD_0LG0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_1RA0LC_1LC0RA_1RF0RD_0RG0RD_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_666_10 : ~halts (TM_from_str "1RB0LE_0LC1RD_---1LA_1RE1RC_1LF0RA_0LG1LE_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_---1RA_1LE1LC_1RF0LA_0RG1RE_1RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_666_11 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LD1LC_0RA1LA_1RD1LF_---0LA_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1RD1RC_0LA1RA_1LD1RF_---0RA_1RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_666_12 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0LA_1RE1RB_1LC0LF_1LC1LG_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD0RA_1LE1LB_1RC0RF_1RC1RG_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_666_13 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RF_1RA0RF_---0LF_0RA1LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RB_1RD1LF_1LA0LF_---0RF_0LA1RG_1RD0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_666_14 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD1LG_1LE0RB_1LF1LD_0LA0LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RB_1LD1RG_1RE0LB_1RF1RD_0RA0RF_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_666_15 : ~halts (TM_from_str "1RB0LE_0RC0LC_0LD1RE_1LB0LD_0RF---_1LG0RA_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_0RD1LE_1RB0RD_0LF---_1RG0LA_0RG1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_666_16 : ~halts (TM_from_str "1RB0LE_0RC0LC_0RD0LA_1LE1RA_1LF0LC_1LB1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_0LD0RA_1RE1LA_1RF0RC_1RB1RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_666_17 : ~halts (TM_from_str "1RB0LE_0RC0LE_1RD0LA_1LE1RG_1LF1RF_1LB1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RE_1LD0RA_1RE1LG_1RF1LF_1RB1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_666_18 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD1RF_1LE0LF_1LA0LD_0RA0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD1LF_1RE0RF_1RA0RD_0LA0LG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_666_19 : ~halts (TM_from_str "1RB0LE_0RC0RB_0LD0RA_1RE---_1LF1LG_0LA1LE_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_0RD0LA_1LE---_1RF1RG_0RA1RE_1RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_666_20 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1LF_0LC1RB_0LG1LC_1LE---_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1RF_0RC1LB_0RG1RC_1RE---_1LB1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_666_21 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RE_0LA1LD_1RF0LG_1LD0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RD1LE_0RA1RD_1LF0RG_1RD0LB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_666_22 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LC1RD_0RG1RA_0LA1LE_0RA1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RC1LD_0LG1LA_0RA1RE_0LA1RA_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_666_23 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0LD_1LA0RB_1LC1LF_1RB0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0RD_1RA0LB_1RC1RF_1LB0RG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_666_24 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0LB_0RA1LF_0LD0RD_1LE1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0RB_0LA1RF_0RD0LD_1RE1RA_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
