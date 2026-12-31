(* CTL7D_6973.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6973) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6973_00 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD1RE_1RB1LC_---0LD_1RF0RA_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD1LE_1LB1RC_---0RD_1LF0LA_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6973_01 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD0RF_1RF1LB_1LC0LE_1RA0RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD0LF_1LF1RB_1RC0RE_1LA0LD_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6973_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LF_0LD1LE_1LF0LE_1RF0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LB_1RD0RF_0RD1RE_1RF0RE_1LF0RG_---1RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6973_03 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD1RC_1RA0LG_1LF1RE_0RG1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD1LC_1LA0RG_1RF1LE_0LG1RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6973_04 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LD0RF_---0RE_0RA1LF_1LE1RG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_1RD0LF_---0LE_0LA1RF_1RE1LG_1LC0RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6973_05 : ~halts (TM_from_str "1RB1LB_1RC0RA_0LD0LG_1LE1LD_1RF0LC_0RA1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LA_0RD0RG_1RE1RD_1LF0RC_0LA1LF_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6973_06 : ~halts (TM_from_str "1RB1LC_0LC0RG_1RF1RD_0RE1LF_1RC1LA_1LA0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LG_1LF1LD_0LE1RF_1LC1RA_1RA0RE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6973_07 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD0RE_1RA1LF_1LG1RC_0LE0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LB_1RD0LE_1LA1RF_1RG1LC_0RE0LA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6973_08 : ~halts (TM_from_str "1RB1LC_1LB0LC_1RD0RE_1RA0RG_1LC1LF_0RB0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB0RC_1LD0LE_1LA0LG_1RC1RF_0LB0RB_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6973_09 : ~halts (TM_from_str "1RB1LC_1LC0LG_0RD0LB_1RF1RE_0RD1RG_1RB---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RG_0LD0RB_1LF1LE_0LD1LG_1LB---_1RA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6973_10 : ~halts (TM_from_str "1RB1LD_0RC1RF_0RD1RB_1RE1RB_1LA0LE_0RA0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_0LD1LB_1LE1LB_1RA0RE_0LA0LG_1RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6973_11 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA1RE_0LC1LC_0LG1RF_---0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA1LE_0RC1RC_0RG1LF_---0LA_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6973_12 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LA1RF_0LA0LE_1RC0RA_0LG0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RA1LF_0RA0RE_1LC0LA_0RG0LG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6973_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LC1LD_1RE0LF_0RF0RA_1LC0RG_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RC1RD_1LE0RF_0LF0LA_1RC0LG_1LD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6973_14 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0LE_1LD1RA_1RG0LF_0LE0RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD0RE_1RD1LA_1LG0RF_0RE0LC_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6973_15 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1LC_1LA1RA_0RE0LF_1RG0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1RC_1RA1LA_0LE0RF_1LG0RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6973_16 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LD0RA_1RC0LA_0LF---_1LD1LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1RD0LA_1LC0RA_0RF---_1RD1RG_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6973_17 : ~halts (TM_from_str "1RB1LE_1RC1LC_0RD0LE_1LA0RB_---1LF_1RA0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RC_0LD0RE_1RA0LB_---1RF_1LA0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6973_18 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0LG_1LE1LD_1RF0LC_---1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0RG_1RE1RD_1LF0RC_---1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6973_19 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LB0LF_0RG0LA_1LB0LE_---0RA_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RB0RF_0LG0RA_1RB0RE_---0LA_1RE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6973_20 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD0RA_1RE0RG_1RF---_1LA1RC_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_0LD0LA_1LE0LG_1LF---_1RA1LC_1LC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6973_21 : ~halts (TM_from_str "1RB1LG_1LB0LC_1RD1LA_0RD1RE_0RF0LF_0LA0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB0RC_1LD1RA_0LD1LE_0LF0RF_0RA0RD_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6973_22 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LD1LE_1LE1LB_0RA1LD_---0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1RD1RE_1RE1RB_0LA1RD_---0RG_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6973_23 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD1RD_1LE1LF_0RA0LC_---1RG_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LA_1RD1LD_1RE1RF_0LA0RC_---1LG_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6973_24 : ~halts (TM_from_str "1RB1RB_1RC0LF_0LD0LG_1LE1LD_1RF0LC_0RA1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_0RD0RG_1RE1RD_1LF0RC_0LA1LF_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
