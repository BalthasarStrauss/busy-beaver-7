(* CTL7D_062.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 62) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_00 : ~halts (TM_from_str "1RB0LC_1RC0RA_1RD0LF_0RE1LF_1LC1RG_1LA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1LD0RF_0LE1RF_1RC1LG_1RA0RC_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_01 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD---_0LE1LD_0LF0LC_1RG1LE_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD---_0RE1RD_0RF0RC_1LG1RE_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_02 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD0LF_0RE1LF_1LC1RA_1LA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1LD0RF_0LE1RF_1RC1LA_1RA0RC_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_03 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD0LF_0RE1LF_1LE1RA_1LA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1LD0RF_0LE1RF_1RE1LA_1RA0RC_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_04 : ~halts (TM_from_str "1RB0LC_1RC1LD_0LB1RD_1LA1RE_0RF0LE_0RG---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_0RB1LD_1RA1LE_0LF0RE_0LG---_1LD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_05 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD1LF_0LA0LB_1LF1RC_0RA1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_1RD1RF_0RA0RB_1RF1LC_0LA1LG_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_062_06 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1LC_0RB0RE_1RF1RG_---1LD_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_1RA1RC_0LB0LE_1LF1LG_---1RD_1RA1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_07 : ~halts (TM_from_str "1RB0LD_0LC---_1RG1LD_1RE0LA_1RF0RD_1LA0RC_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_1LG1RD_1LE0RA_1LF0LD_1RA0LC_1LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_08 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RF_1LE0RG_0LA1LC_1RG0RA_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LF_1RE0LG_0RA1RC_1LG0LA_0LD1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_09 : ~halts (TM_from_str "1RB0LD_0RC0LE_1RD0RA_0RE0LB_0LF1RG_1LA1LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1LD0LA_0LE0RB_0RF1LG_1RA1RF_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_10 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RD_1LA1LE_0LA0LG_1RA0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LD_1RA1RE_0RA0RG_1LA0LD_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_11 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RD_1LA1LE_0LA0LG_1RA1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LD_1RA1RE_0RA0RG_1LA1RB_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_12 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RD_1LA1LE_0LA0RD_1RA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LD_1RA1RE_0RA0LD_1LA0LG_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_13 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RD_1LA1LE_0LA0RD_1RA1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LD_1RA1RE_0RA0LD_1LA1LG_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_14 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RD_1LA1LE_0LA1LB_1RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LD_1RA1RE_0RA1RB_1LA1LG_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_15 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RD_1LA1LE_0LA1LG_1RA0RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LD_1RA1RE_0RA1RG_1LA0LD_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_16 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RB_1LE1LA_0RE1LF_1LA---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LB_1RE1RA_0LE1RF_1RA---_0LA0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_17 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RB_1LE1LA_1LA0LF_0RD---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LB_1RE1RA_1RA0RF_0LD---_0LA0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_18 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1RA_0RE0LA_0LC0LF_1RC1LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD1LA_0LE0RA_0RC0RF_1LC1RB_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_19 : ~halts (TM_from_str "1RB0LD_0RC1RA_1LD0RA_1LE1LC_0LA0LF_1LG1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LA_1RD0LA_1RE1RC_0RA0RF_1RG1RB_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_20 : ~halts (TM_from_str "1RB0LD_1LC0RD_1RA0LB_1RG0LE_0LF0RA_1RF1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_1LA0RB_1LG0RE_0RF0LA_1LF1LA_---0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_21 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LE1LD_1LC1RE_1LA0RD_0RG1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_0RE1RD_1RC1LE_1RA0LD_0LG1LB_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_22 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD1RC_1RG1LE_0LB1LA_1RA0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD1LC_1LG1RE_0RB1RA_1LA0RF_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_23 : ~halts (TM_from_str "1RB0LD_1RC---_1LA1RA_1RF1LE_0LF1LD_1RF0RG_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RA1LA_1LF1RE_0RF1RD_1LF0LG_0RA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_24 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RB_1LE1LF_0LG0LA_0RG0RA_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1LD0LB_1RE1RF_0RG0RA_0LG0LA_0RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
