(* CTL7D_5153.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5153) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5153_00 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RD0LC_0LB0RF_1LC0LG_0RG---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LD0RC_0RB0LF_1RC0RG_0LG---_1LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5153_01 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RG0LD_1RE1LG_1LF---_1RD0LC_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0LG0RD_1LE1RG_1RF---_1LD0RC_1RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5153_02 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD1LB_1RE0LE_0LB0LF_---1LA_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD1RB_1LE0RE_0RB0RF_---1RA_1LE0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5153_03 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RF1RB_1LE1LD_1LB0LB_0RA1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_1LF1LB_1RE1RD_1RB0RB_0LA1LF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5153_04 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RA_0LD1LE_1LB1LF_0LA0LF_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LA_0RD1RE_1RB1RF_0RA0RF_0LG0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5153_05 : ~halts (TM_from_str "1RB0RG_1RC0LC_0LD0RA_1LG0LE_0LC1LF_0RG---_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_0RD0LA_1RG0RE_0RC1RF_0LG---_1RB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5153_06 : ~halts (TM_from_str "1RB0RG_1RC0LC_1RD1RB_1LE0RA_1LF0LE_1RD0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_1LD1LB_1RE0LA_1RF0RE_1LD0RD_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5153_07 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RF_0LA0LE_0LA1LD_0LB---_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1LF_0RA0RE_0RA1RD_0RB---_0RE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5153_08 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0LF0LE_0LA1LD_1RB0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0LA_0RF0RE_0RA1RD_1LB0RF_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5153_09 : ~halts (TM_from_str "1RB0RG_1RC1RC_1RD1RB_1LE0RA_1LF0LE_1RD0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LC_1LD1LB_1RE0LA_1RF0RE_1LD0RD_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5153_10 : ~halts (TM_from_str "1RB1LA_0LA1LC_1LE1LD_0LE0LB_1RE1RF_---0RG_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_1RE1RD_0RE0RB_1LE1LF_---0LG_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5153_11 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RA0LD_0LE1LB_1LF1LG_0RA---_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_1LA0RD_0RE1RB_1RF1RG_0LA---_0RD0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5153_12 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LA0RA_1LE0RF_0LB---_0RG1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_0RA0LA_1RE0LF_0RB---_0LG1LB_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5153_13 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LA1RD_0LB0RE_1LD0RF_0RG1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_0RA1LD_0RB0LE_1RD0LF_0LG1LB_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5153_14 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LC1LD_1RA1LG_---0RF_0RF0RB_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0RC1RD_1LA1RG_---0LF_0LF0LB_0RD0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5153_15 : ~halts (TM_from_str "1RB1LA_1RC0RA_0LD0RG_1LE1LD_1LF0LE_1RB0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_0RD0LG_1RE1RD_1RF0RE_1LB0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5153_16 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RD0LC_1RE0RC_1LB1RF_0LF1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LD0RC_1LE0LC_1RB1LF_0RF1LG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5153_17 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0RF_1LE1LE_1RA1LF_1LE0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LG_1LD0LF_1RE1RE_1LA1RF_1RE0RD_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5153_18 : ~halts (TM_from_str "1RB1LB_1LA0LC_0LG0LD_1RE---_0RF0LC_0RC1RE_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0RC_0RG0RD_1LE---_0LF0RC_0LC1LE_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5153_19 : ~halts (TM_from_str "1RB1LB_1LA0LC_0LG1LD_1RE1RF_1LA0RD_0RD0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0RC_0RG1RD_1LE1LF_1RA0LD_0LD0RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5153_20 : ~halts (TM_from_str "1RB1LB_1LC0LA_0RD1RD_1RE0LD_1RF0RD_1LB0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_0LD1LD_1LE0RD_1LF0LD_1RB0LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5153_21 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LD1LD_0RA0LC_---0RF_0RC1RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0RD1RD_0LA0RC_---0LF_0LC1LG_1RC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5153_22 : ~halts (TM_from_str "1RB1LB_1RC0LA_0LD0RB_---1RE_1LF1LG_1LC1LE_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0RD0LB_---1LE_1RF1RG_1RC1RE_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5153_23 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LB1LD_1RE0LD_1RF0RD_1LB0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RB1RD_1LE0RD_1LF0LD_1RB0LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5153_24 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LD0RB_---1LE_1LD1LF_1LA0LG_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RD0LB_---1RE_1RD1RF_1RA0RG_1LC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
