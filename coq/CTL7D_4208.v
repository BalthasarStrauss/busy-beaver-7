(* CTL7D_4208.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4208) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4208_00 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD0LG_---0LE_1LC1RA_1RE1LB_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RD0RG_---0RE_1RC1LA_1LE1RB_1RF1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4208_01 : ~halts (TM_from_str "1RB0RC_1RC0RG_1RD0LG_1RE0RA_0LF---_1LC0LG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LG_1LD0RG_1LE0LA_0RF---_1RC0RG_1RF1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4208_02 : ~halts (TM_from_str "1RB0RD_0LB1LC_0LD0RD_1RE0LE_1RF1LG_1LB0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RB1RC_0RD0LD_1LE0RE_1LF1RG_1RB0RA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4208_03 : ~halts (TM_from_str "1RB0RD_0LC0LF_1LD1LC_1RE0LB_0LC0RF_1RG1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RF_1RD1RC_1LE0RB_0RC0LF_1LG1LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4208_04 : ~halts (TM_from_str "1RB0RD_0LC0RE_0RD1LD_0LE0LF_1RA1LB_1LE0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LE_0LD1RD_0RE0RF_1LA1RB_1RE0RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4208_05 : ~halts (TM_from_str "1RB0RD_0LC1LC_0LD1LC_1RE0LE_1RF0LG_1LB0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RC_0RD1RC_1LE0RE_1LF0RG_1RB0RA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4208_06 : ~halts (TM_from_str "1RB0RD_0LC1LD_1RE1LA_0LG1LB_0RF0LD_1LC1RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RD_1LE1RA_0RG1RB_0LF0RD_1RC1LC_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4208_07 : ~halts (TM_from_str "1RB0RD_0LC1RE_0LD1LC_1RE0LD_1RA1RF_0RG1LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LE_0RD1RC_1LE0RD_1LA1LF_0LG1RB_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4208_08 : ~halts (TM_from_str "1RB0RD_0LC1RF_0RA1LD_1RC0LE_0LD1RB_1RG---_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LF_0LA1RD_1LC0RE_0RD1LB_1LG---_1RG0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4208_09 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0RF_1RE0LE_1LD0LF_1LA1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_1LD0LF_1LE0RE_1RD0RF_1RA1LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4208_10 : ~halts (TM_from_str "1RB0RD_0RC0RG_0RD---_1LD1LE_1RA0LF_0LG1LF_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LG_0LD---_1RD1RE_1LA0RF_0RG1RF_0LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4208_11 : ~halts (TM_from_str "1RB0RD_0RC0RG_1RD1RB_1LE---_1LF1LE_0LA0LE_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LG_1LD1LB_1RE---_1RF1RE_0RA0RE_0LF1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4208_12 : ~halts (TM_from_str "1RB0RD_0RC1RG_0LD1RE_1LA0RE_1LF0RB_0LC0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LG_0RD1LE_1RA0LE_1RF0LB_0RC0RE_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4208_13 : ~halts (TM_from_str "1RB0RD_1LC---_0LF1RA_1RE0RG_1LE1LC_1LD1LF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RF1LA_1LE0LG_1RE1RC_1RD1RF_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4208_14 : ~halts (TM_from_str "1RB0RD_1LC---_1RG1LD_1RA0RE_0LF1LE_1RC0LC_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LG1RD_1LA0LE_0RF1RE_1LC0RC_1RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4208_15 : ~halts (TM_from_str "1RB0RD_1LC0LF_1LE1RD_1LF1RC_1RA1LE_1LB0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_1RE1LD_1RF1LC_1LA1RE_1RB0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4208_16 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RA1LB_---1RE_0RF1RF_0LC1RA_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_1LA1RB_---1LE_0LF1LF_0RC1LA_1LB1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4208_17 : ~halts (TM_from_str "1RB0RD_1LC0RD_0LA0LD_0RE0LF_1RA0RG_0LC0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LD_0RA0RD_0LE0RF_1LA0LG_0RC0RA_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4208_18 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_1RF1RG_1RB1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_1LF1LG_1LB1LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4208_19 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_1RF1RG_1RD1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_1LF1LG_1LD1LA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4208_20 : ~halts (TM_from_str "1RB0RD_1LC1LD_0LA0RA_1LE1RA_1LF1LG_1LB0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RD_0RA0LA_1RE1LA_1RF1RG_1RB0RE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4208_21 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RA1RF_1LB0RG_1RG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA0RB_1LA1LF_1RB0LG_1LG1LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4208_22 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LD0LC_1LA0LB_0RA1RF_1RG0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_0RD0RC_1RA0RB_0LA1LF_1LG0RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4208_23 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LE1LD_1LA1LC_1RG0LF_---1LB_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_0RE1RD_1RA1RC_1LG0RF_---1RB_0LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4208_24 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF0RD_1RD1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_0LF0LD_1LD1LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
