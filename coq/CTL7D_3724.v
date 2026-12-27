(* CTL7D_3724.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3724) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3724_00 : ~halts (TM_from_str "1RB1RF_1LC0LF_1LD0LD_1RE0LC_0RF0RC_1RA0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RF_1RD0RD_1LE0RC_0LF0LC_1LA0LG_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3724_01 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LD0LC_0RE0LA_1RE1LD_0RA0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RD0RC_0LE0RA_1LE1RD_0LA0LG_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3724_02 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_0RE0LG_---0LB_1RB1RD_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_0LE0RG_---0RB_1LB1LD_1LB0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3724_03 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RA0LD_1LE1LB_0LC0LA_0LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_0LA0RD_1RE1RB_0RC0RA_0RD0LG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3724_04 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RD0LC_1LE0RD_1RA0LE_1RC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1LD0RC_1RE0LD_1LA0RE_1LC0LG_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3724_05 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0RC_1LE---_1LA1RA_1LG0LF_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0RD0LC_1RE---_1RA1LA_1RG0RF_1LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3724_06 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA1RD_0RG1LE_1LB0LE_0RC1RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA1LD_0LG1RE_1RB0RE_0LC1LF_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3724_07 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA0LD_1LC1RG_0RF0RC_1RA0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RA0RD_1RC1LG_0LF0LC_1LA0RC_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3724_08 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RB0LD_1LE0LC_1RF0RG_1RA0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_1LB0RD_1RE0RC_1LF0LG_1LA0LE_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3724_09 : ~halts (TM_from_str "1RB1RF_1LC1LA_0RD0LB_0RE1RD_---1LF_1LB0RG_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_0LD0RB_0LE1LD_---1RF_1RB0LG_0RC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3724_10 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD0LB_---1RE_1LD1LF_1LB0RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1LD0RB_---1LE_1RD1RF_1RB0LG_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3724_11 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD0LB_1LB1LE_0RG1RA_1LF0RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1LD0RB_1RB1RE_0LG1LA_1RF0LE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3724_12 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD0LB_1RE1LD_---1LF_1LB0RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1LD0RB_1LE1RD_---1RF_1RB0LG_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3724_13 : ~halts (TM_from_str "1RB1RF_1LC1LG_0LD0RD_1LF1RE_1LF---_0RA0LB_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RG_0RD0LD_1RF1LE_1RF---_0LA0RB_0RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3724_14 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RG---_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LG---_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3724_15 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RC0LD_1LA1LC_1RA---_0RG0LD_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0LC0RD_1RA1RC_1LA---_0LG0RD_0LB1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3724_16 : ~halts (TM_from_str "1RB1RF_1RC0LA_1LD1RA_1LE0LD_1LB1LE_1LG0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RA_1RD1LA_1RE0RD_1RB1RE_1RG0LB_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3724_17 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD---_1LE0LE_1RF1LD_1RA0RG_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD---_1RE0RE_1LF1RD_1LA0LG_0RD0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3724_18 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RF_0LE0LD_1RE1LC_0RC0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1LF_0RE0RD_1LE1RC_0LC0LA_---1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3724_19 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD1LF_1RA1LB_1LC1RG_1RE0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1RD1RF_1LA1RB_1RC1LG_1LE0LA_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3724_20 : ~halts (TM_from_str "1RB1RG_0LC0LE_1RA1LD_0LC1LF_---0RC_0LE1LD_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_1LA1RD_0RC1RF_---0LC_0RE1RD_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3724_21 : ~halts (TM_from_str "1RB1RG_0LC1RF_0RF0LD_1LE0LD_1LC0RD_1RE1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LF_0LF0RD_1RE0RD_1RC0LD_1LE1LA_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3724_22 : ~halts (TM_from_str "1RB1RG_0RC---_0RD0LF_1RE0RA_0RF1LD_1LG0LG_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_0LD0RF_1LE0LA_0LF1RD_1RG0RG_1LC1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3724_23 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD0LA_1RE0RD_1LB0RA_0LB0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD0RA_1LE0LD_1RB0LA_0RB0RE_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3724_24 : ~halts (TM_from_str "1RB1RG_0RC0RB_0RD0LE_1RE0LF_1LD1RA_0RE0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LB_0LD0RE_1LE0RF_1RD1LA_0LE0RA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
