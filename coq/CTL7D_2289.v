(* CTL7D_2289.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2289) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2289_00 : ~halts (TM_from_str "1RB0RC_1LA---_1RG0LD_1RE0LC_0RF1RF_1LD0LA_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1LG0RD_1LE0RC_0LF1LF_1RD0RA_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2289_01 : ~halts (TM_from_str "1RB0RC_1LA0RE_0LD1LC_0RB0LF_---1RF_1RG1LA_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LE_0RD1RC_0LB0RF_---1LF_1LG1RA_1RC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2289_02 : ~halts (TM_from_str "1RB0RC_1LA1LC_1LF1RD_1LE1RA_---0LF_1LG1LE_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RC_1RF1LD_1RE1LA_---0RF_1RG1RE_0RB1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2289_03 : ~halts (TM_from_str "1RB0RC_1LC0LD_1LF1RD_0LE1LB_1RA0RF_1RG1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1RF1LD_0RE1RB_1LA0LF_1LG1LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2289_04 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RF0LD_1LE0RG_1LB0RD_1RE0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1LF0RD_1RE0LG_1RB0LD_1LE0LA_0LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2289_05 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RD0LB_1RA0LE_0RC1RF_1RE---_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LD0RB_1LA0RE_0LC1LF_1LE---_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2289_06 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RD0LD_1RE1LG_1LF---_1RA0LF_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0LD0RD_1LE1RG_1RF---_1LA0RF_0RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2289_07 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE1LG_1LC1LF_0LA1LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE1RG_1RC1RF_0RA1RB_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2289_08 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_0LE1LF_1LA1LC_1LG1LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_0RE1RF_1RA1RC_1RG1RD_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2289_09 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_0LE1LF_1RD1LC_1LG0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_0RE1RF_1LD1RC_1RG0LA_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2289_10 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RA0LB_1LE1RA_0LF0LG_0LB1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_1LA0RB_1RE1LA_0RF0RG_0RB1RD_1LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2289_11 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RA0LD_1LE0RG_0LF0LB_0RB0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_1LA0RD_1RE0LG_0RF0RB_0LB0RE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2289_12 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD1RC_1RE0LD_0RB0RC_1RG0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1RD1LC_1LE0RD_0LB0LC_1LG0RE_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2289_13 : ~halts (TM_from_str "1RB0RC_1LC1LD_0LE0LD_0LB1RE_0RF0RA_0RD1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_0RE0RD_0RB1LE_0LF0LA_0LD1LG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2289_14 : ~halts (TM_from_str "1RB0RC_1LC1LG_0RE0LD_0LB---_1LB1RF_1RD0RA_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_0LE0RD_0RB---_1RB1LF_1LD0LA_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2289_15 : ~halts (TM_from_str "1RB0RC_1LC1LG_1LD0LB_1RE0LB_---0LF_1RA0RF_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_1RD0RB_1LE0RB_---0RF_1LA0LF_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2289_16 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LD0LD_1RE0LC_0RB1RF_1RG---_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1RD0RD_1LE0RC_0LB1LF_1LG---_0LD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2289_17 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_0LB0LG_1RF1RA_1LB---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1LA0RD_0RB0RG_1LF1LA_1RB---_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2289_18 : ~halts (TM_from_str "1RB0RC_1RC0LC_1LD0RE_1LE0LD_0LF0RF_1RG1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RC_1RD0LE_1RE0RD_0RF0LF_1LG1RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2289_19 : ~halts (TM_from_str "1RB0RC_1RC0LF_1LD1LC_1RE0RD_1LB0RF_0LG0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RF_1RD1RC_1LE0LD_1RB0LF_0RG0LA_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2289_20 : ~halts (TM_from_str "1RB0RC_1RC0RD_1RD---_0LE1LE_1RF1LD_0RB1RG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LD_1LD---_0RE1RE_1LF1RD_0LB1LG_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2289_21 : ~halts (TM_from_str "1RB0RC_1RC0RF_0LD1LA_0LF1LE_0LE1LC_0RA0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_0RD1RA_0RF1RE_0RE1RC_0LA0LG_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2289_22 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD0RE_0LB0LA_1RF0RD_0LD0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LF_1RD0LE_0RB0RA_1LF0LD_0RD0LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2289_23 : ~halts (TM_from_str "1RB0RD_0LC1RA_1LG1LD_1LE1RB_1LF1LC_1RD0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LA_1RG1RD_1RE1LB_1RF1RC_1LD0RE_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2289_24 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0LA_1LE1RE_1LF1RA_0LA0LG_1LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1LD0RA_1RE1LE_1RF1LA_0RA0RG_1RF1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
