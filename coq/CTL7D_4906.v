(* CTL7D_4906.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4906) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4906_00 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1LD_1RE1LA_0LG1RA_0RB0LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1RD_1LE1RA_0RG1LA_0LB0RE_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4906_01 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RA1LD_1RE1LA_0LG0RB_1LA0LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1LA1RD_1LE1RA_0RG0LB_1RA0RE_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4906_02 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA1LC_1RG1RE_1LF0RA_0LC1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA1RC_1LG1LE_1RF0LA_0RC1RC_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4906_03 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LD1LC_0LE0LA_0RF1RB_0LG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_1RD1RC_0RE0RA_0LF1LB_0RG---_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4906_04 : ~halts (TM_from_str "1RB0LF_0LC1LE_1LD1RD_1RE0LA_1LA0RD_1LG1RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RE_1RD1LD_1LE0RA_1RA0LD_1RG1LC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4906_05 : ~halts (TM_from_str "1RB0LF_0LC1LF_0LD1LC_1RE0LE_1RA1LG_---0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RF_0RD1RC_1LE0RE_1LA1RG_---0LD_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4906_06 : ~halts (TM_from_str "1RB0LF_0LC1LF_0LD1LC_1RE0LE_1RA1LG_0LD0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RF_0RD1RC_1LE0RE_1LA1RG_0RD0LD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4906_07 : ~halts (TM_from_str "1RB0LF_0LC1RB_0LD1LC_1RE0LE_1RA1LG_---0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_0RD1RC_1LE0RE_1LA1RG_---0LD_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4906_08 : ~halts (TM_from_str "1RB0LF_0LC1RG_1LD1LC_1LE1LD_0LF0LE_1RF0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_1RD1RC_1RE1RD_0RF0RE_1LF0LB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4906_09 : ~halts (TM_from_str "1RB0LF_0LC1RG_1LD1LC_1LE1LD_1RF0LE_1RF0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_1RD1RC_1RE1RD_1LF0RE_1LF0LB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4906_10 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RG1LD_1LE1LC_0RA0LC_1RE1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_1LG1RD_1RE1RC_0LA0RC_1LE1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4906_11 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LC1RD_0LE0LD_1RE0RA_1LG1RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RC1LD_0RE0RD_1LE0LA_1RG1LD_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4906_12 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LE_0LE0LD_1RA0LC_1RF1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1RE_0RE0RD_1LA0RC_1LF1LG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4906_13 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RE_0LE1RA_1RC0RG_0RB0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LE_0RE1LA_1LC0LG_0LB0RA_0LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4906_14 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0LE_1LD0LA_1LA---_1LC0RB_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD0RE_1RD0RA_1RA---_1RC0LB_0LA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4906_15 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD1LC_1RE0LB_0RG1LF_---0LD_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD1RC_1LE0RB_0LG1RF_---0RD_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4906_16 : ~halts (TM_from_str "1RB0LF_0RC1LF_1LD0RB_0LE1LG_1RA1LC_0LA1RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RF_1RD0LB_0RE1RG_1LA1RC_0RA1LD_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4906_17 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LC0LD_0RA1LE_0LA1LF_0LA0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_1RC0RD_0LA1RE_0RA1RF_0RA0LG_0RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4906_18 : ~halts (TM_from_str "1RB0LF_0RC1RC_1LD0RG_0LE1LD_1RF0LD_1RG---_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_1RD0LG_0RE1RD_1LF0RD_1LG---_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4906_19 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD0RA_1LE1RD_0LA1LA_1LE1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD0LA_1RE1LD_0RA1RA_1RE1RG_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4906_20 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD1RB_1LE0RA_1RG1LF_0LE0LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD1LB_1RE0LA_1LG1RF_0RE0RC_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4906_21 : ~halts (TM_from_str "1RB0LF_0RC1RF_1LD0RA_1LE1RD_0LA0LD_1RG0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_1RD0LA_1RE1LD_0RA0RD_1LG0LC_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4906_22 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD0LA_1RE1RA_1RF---_1LA1LF_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1LD0RA_1LE1LA_1LF---_1RA1RF_0LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4906_23 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LD0LA_1RE1RD_1LC0RD_0RD0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0RC_1RD0RA_1LE1LD_1RC0LD_0LD0RG_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4906_24 : ~halts (TM_from_str "1RB0LF_1LB1RC_0RE0LD_---1RE_1LF1RE_1LG1LA_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1LC_0LE0RD_---1LE_1RF1LE_1RG1RA_0LB1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
