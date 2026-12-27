(* CTL7D_4103.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4103) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4103_00 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD1RA_0LE---_1LA1LF_1LB1LE_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD1LA_0RE---_1RA1RF_1RB1RE_1RF0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4103_01 : ~halts (TM_from_str "1RB1LG_0RC0LE_1LD0LA_1LB1LC_1RF1LE_0RB1RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1RD0RA_1RB1RC_1LF1RE_0LB1LC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4103_02 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RA_0LE---_1LF1LD_1RA0LC_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_1RD0LA_0RE---_1RF1RD_1LA0RC_0RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4103_03 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD0LA_1LE1LB_1RD1LC_---1RB_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD0RA_1RE1RB_1LD1RC_---1LB_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4103_04 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1LA_1LE0LA_0RB0LF_1RB0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD1RA_1RE0RA_0LB0RF_1LB0RD_0RD---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4103_05 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD1RA_1RE---_1LF0RA_1LG1LA_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LG_1LD1LA_1LE---_1RF0LA_1RG1RA_0RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4103_06 : ~halts (TM_from_str "1RB1LG_0RC1LA_1RD1LF_1RE0RD_1LE0LC_1LF1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RA_1LD1RF_1LE0LD_1RE0RC_1RF1LB_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4103_07 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LC1LD_1LA0RE_---1RF_0RG0RF_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RD_1RC1RD_1RA0LE_---1LF_0LG0LF_0RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4103_08 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD1RD_0LE0RC_0RA0LC_0RE---_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD1LD_0RE0LC_0LA0RC_0LE---_1LG0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4103_09 : ~halts (TM_from_str "1RB1LG_0RC1RF_1RD1RB_1LE0LD_1LB1LD_1LA1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1LD1LB_1RE0RD_1RB1RD_1RA1LC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4103_10 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA0LB_0RA0RE_0LF0LG_0RA0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA0RB_0LA0LE_0RF0RG_0LA0RC_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4103_11 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LF1LD_1RB1LC_1LD1RD_1RD0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RF1RD_1LB1RC_1RD1LD_1LD0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4103_12 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA0LD_0RC1LC_0LF0RD_0RB---_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA0RD_0LC1RC_0RF0LD_0LB---_0RA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4103_13 : ~halts (TM_from_str "1RB1LG_1LC0RG_1LD1RC_1LE0LD_1LF0RC_1LA---_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LG_1RD1LC_1RE0RD_1RF0LC_1RA---_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4103_14 : ~halts (TM_from_str "1RB1LG_1LC1LE_1LD0LC_1LA0LB_---0RF_0RD1RA_1RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RE_1RD0RC_1RA0RB_---0LF_0LD1LA_1LG1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4103_15 : ~halts (TM_from_str "1RB1LG_1LC1LF_0LD0LB_1LE---_1RF1RE_1RG0RE_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RF_0RD0RB_1RE---_1LF1LE_1LG0LE_1RC0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4103_16 : ~halts (TM_from_str "1RB1LG_1LC1LF_1LA1RD_0RG0LE_---1LB_0LE1RG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RF_1RA1LD_0LG0RE_---1RB_0RE1LG_1LF0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4103_17 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LE0RD_1RF1RC_0LF0LC_1RA1LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_1RE0LD_1LF1LC_0RF0RC_1LA1RA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4103_18 : ~halts (TM_from_str "1RB1LG_1LC1RC_1RF1LD_1LE0RF_1RF---_1LD0RA_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LC_1LF1RD_1RE0LF_1LF---_1RD0LA_1LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4103_19 : ~halts (TM_from_str "1RB1LG_1LC1RE_0RE1LD_1LC0LA_0RF0LC_---0RA_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0LE1RD_1RC0RA_0LF0RC_---0LA_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4103_20 : ~halts (TM_from_str "1RB1LG_1RC0LA_1LD1RB_1LE0LE_1RF0LD_0RC0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1RD1LB_1RE0RE_1LF0RD_0LC0LD_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4103_21 : ~halts (TM_from_str "1RB1LG_1RC0LB_1RD1RD_1LE1RF_1LA0RD_1RE0RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RB_1LD1LD_1RE1LF_1RA0LD_1LE0LB_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4103_22 : ~halts (TM_from_str "1RB1LG_1RC0LF_0LD1RE_0LA1LD_---0RF_0RG0LA_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_0RD1LE_0RA1RD_---0LF_0LG0RA_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4103_23 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0RB_1LB0LE_1LA1LF_0LC---_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD0LB_1RB0RE_1RA1RF_0RC---_1RD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4103_24 : ~halts (TM_from_str "1RB1LG_1RC1LB_0RD1RC_0RE1RA_1LE0LF_---0LA_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RB_0LD1LC_0LE1LA_1RE0RF_---0RA_0RB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
