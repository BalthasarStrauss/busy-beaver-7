(* CTL7D_4854.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4854) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4854_00 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LB_0RA1RG_1RD0LA_1LB1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RB_0LA1LG_1LD0RA_1RB1LE_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4854_01 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1RD_0RG1RC_1LA0LA_1RB---_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RE1LD_0LG1LC_1RA0RA_1LB---_0RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4854_02 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1RD_0RG1RC_1LA0LA_1RB---_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RE1LD_0LG1LC_1RA0RA_1LB---_0RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4854_03 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LD0LB_0RE0RB_1RF0LC_0RA1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0RD0RB_0LE0LB_1LF0RC_0LA1RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4854_04 : ~halts (TM_from_str "1RB0LE_1LC1LF_0LD1LC_1RE1RA_0RB0RD_1RD0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_0RD1RC_1LE1LA_0LB0LD_1LD0RG_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4854_05 : ~halts (TM_from_str "1RB0LE_1LC1RB_0RB0LD_1LA1RC_0LC1LF_1LG1RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_0LB0RD_1RA1LC_0RC1RF_1RG1LG_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4854_06 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LA0RD_1RC1LA_1LF1RF_1LG0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1RA0LD_1LC1RA_1RF1LF_1RG0RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4854_07 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA1LC_---1RE_1RG0RF_1RE0LC_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA1RC_---1LE_1LG0LF_1LE0RC_1RF1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4854_08 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LE1LD_0LC0RA_0RB1LC_0RG1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RE1RD_0RC0LA_0LB1RC_0LG1LA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4854_09 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LE1LD_0LC0RE_0RB1LC_0RG1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RE1RD_0RC0LE_0LB1RC_0LG1LA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4854_10 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD0LC_0LA0RB_1LC0LA_0RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LD0RC_0RA0LB_1RC0RA_0LA0LG_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4854_11 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD0LC_1LA0RB_0LF0LA_0LB---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1LD0RC_1RA0LB_0RF0RA_0RB---_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4854_12 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD0RB_0RB0LE_1LG1RF_1LB---_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1RD0LB_0LB0RE_1RG1LF_1RB---_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4854_13 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD0RB_0RB0LE_1LG1RF_1LF0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1RD0LB_0LB0RE_1RG1LF_1RF0RA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4854_14 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD0RB_1LF0LE_1LG1RD_0RC0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1RD0LB_1RF0RE_1RG1LD_0LC0RA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4854_15 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD0RB_1RE0LB_1LF0LG_0LA1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1LD0LB_1LE0RB_1RF0RG_0RA1RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4854_16 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD0RE_1RC0LE_1RG1RF_1LF0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD0LE_1LC0RE_1LG1LF_1RF0RB_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4854_17 : ~halts (TM_from_str "1RB0LE_1RC0LE_1LD1RG_0LE1LD_1RF1LE_0RB0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_1RD1LG_0RE1RD_1LF1RE_0LB0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4854_18 : ~halts (TM_from_str "1RB0LE_1RC0LE_1RD0RB_1LE0RF_1LB0LB_0RA0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_1LD0LB_1RE0LF_1RB0RB_0LA0LG_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4854_19 : ~halts (TM_from_str "1RB0LE_1RC0LE_1RD0RB_1LE0RF_1LB0LB_0RA1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_1LD0LB_1RE0LF_1RB0RB_0LA1LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4854_20 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RB_0RA1LA_1RB1LA_1RB1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_1RD0LB_0LA1RA_1LB1RA_1LB1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4854_21 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RB_0RB1LA_1RB1LA_1RB1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_1RD0LB_0LB1RA_1LB1RA_1LB1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4854_22 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD0LA_1LA1RG_1RB1LA_---1LC_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_1LD0RA_1RA1LG_1LB1RA_---1RC_0LE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4854_23 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD1RA_1LE1RG_1RF1LA_0LC1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_1LD1LA_1RE1LG_1LF1RA_0RC1RC_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4854_24 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD0LF_0LE1LD_1RA0LC_0RC1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD0RF_0RE1RD_1LA0RC_0LC1RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
