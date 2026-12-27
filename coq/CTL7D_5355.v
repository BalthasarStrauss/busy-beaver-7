(* CTL7D_5355.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5355) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5355_00 : ~halts (TM_from_str "1RB0RB_1RC0LB_1RD1LG_0LE1RG_0RC1LF_0RF1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RB_1LD1RG_0RE1LG_0LC1RF_0LF1RD_---1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5355_01 : ~halts (TM_from_str "1RB0RB_1RC0LE_1RD1RE_1LB1RC_0RF0LD_1RG---_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_1LD1LE_1RB1LC_0LF0RD_1LG---_1RE1LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5355_02 : ~halts (TM_from_str "1RB0RC_0LC0LC_---1RD_1LE0LE_1LF1LE_0RG1LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RC_---1LD_1RE0RE_1RF1RE_0LG1RC_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5355_03 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RE1LD_1RA1RF_1RD0LC_---0LG_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_1LE1RD_1LA1LF_1LD0RC_---0RG_0RE1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5355_04 : ~halts (TM_from_str "1RB0RC_0LC1LB_0RF1RD_1LD0LE_0RA1LB_1RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RB_0LF1LD_1RD0RE_0LA1RB_1LG---_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5355_05 : ~halts (TM_from_str "1RB0RC_0LC1LE_---1RD_1LB0LB_1LF1LE_0RG1LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RE_---1LD_1RB0RB_1RF1RE_0LG1RC_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5355_06 : ~halts (TM_from_str "1RB0RC_0LC1RE_---1RD_1LB0LE_1LF1LE_0RG1LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LE_---1LD_1RB0RE_1RF1RE_0LG1RC_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5355_07 : ~halts (TM_from_str "1RB0RC_0LC1RE_---1RD_1LE0LE_1LF1LE_0RG0LE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LE_---1LD_1RE0RE_1RF1RE_0LG0RE_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5355_08 : ~halts (TM_from_str "1RB0RC_1LC---_1RA0RD_1RF0LE_1LD0LF_1LE0RG_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LA0LD_1LF0RE_1RD0RF_1RE0LG_1LC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5355_09 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF1LD_1LE---_0LB0LG_0RA1RF_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF1RD_1RE---_0RB0RG_0LA1LF_0RG0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5355_10 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RG_0LF1RE_1RG1LF_1RG0LA_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD0LG_0RF1LE_1LG1RF_1LG0RA_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5355_11 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RG_---1RE_0LF0RG_1LB1LE_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RD_1RB1LG_---1LE_0RF0LG_1RB1RE_1LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5355_12 : ~halts (TM_from_str "1RB0RD_0LC---_0LF1LD_1RE1LE_0LF0LD_1RG1LF_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_0RF1RD_1LE1RE_0RF0RD_1LG1RF_0LA0LC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5355_13 : ~halts (TM_from_str "1RB0RD_0LC1RG_1LE1RD_1LD0LB_1RF1RE_0RA1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LG_1RE1LD_1RD0RB_1LF1LE_0LA1LF_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5355_14 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0RF_1LE0RG_1RB1LF_0LE0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_1LD0LF_1RE0LG_1LB1RF_0RE0RD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5355_15 : ~halts (TM_from_str "1RB0RD_0RC0RE_1LD---_1LE0LB_0LG0RF_1RA0LC_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LE_1RD---_1RE0RB_0RG0LF_1LA0RC_0LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5355_16 : ~halts (TM_from_str "1RB0RD_0RC0RE_1LD---_1LE1LD_0LG0RF_1RA0LC_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LE_1RD---_1RE1RD_0RG0LF_1LA0RC_0LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5355_17 : ~halts (TM_from_str "1RB0RD_1LC---_1RE1LD_0LC0LF_0RA0RG_1LC1RB_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LE1RD_0RC0RF_0LA0LG_1RC1LB_1LE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5355_18 : ~halts (TM_from_str "1RB0RD_1LC0LC_---1RA_0RE1RC_1LF1LE_0RG0LG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_---1LA_0LE1LC_1RF1RE_0LG0RG_1LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5355_19 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RE1LD_0LC0LB_0RA0RF_1RE0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1LE1RD_0RC0RB_0LA0LF_1LE0LB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5355_20 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RA0LD_1RE0LB_1RF---_0LG0RF_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RA_1LA0RD_1LE0RB_1LF---_0RG0LF_0LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5355_21 : ~halts (TM_from_str "1RB0RD_1LC1LG_1LE1RA_0LC0RC_1RF0LB_---0RA_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_1RE1LA_0RC0LC_1LF0RB_---0LA_0RE1RD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5355_22 : ~halts (TM_from_str "1RB0RD_1LC1RB_---1RA_1RE1RC_1LF1LF_1LG1LF_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_---1LA_1LE1LC_1RF1RF_1RG1RF_0LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5355_23 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RA1LB_---0RE_1RG0LF_1RG1LF_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_1LA1RB_---0LE_1LG0RF_1LG1RF_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5355_24 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD1LB_0RE1LE_1RA0LC_---1RG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_1LD1RB_0LE1RE_1LA0RC_---1LG_1RE0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
