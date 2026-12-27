(* CTL7D_2781.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2781) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2781_00 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0RF_1LE1RC_1LE0RA_0LA1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD0LF_1RE1LC_1RE0LA_0RA1LE_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2781_01 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD0RD_1LE0LF_0LE0LA_1RA0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD0LD_1RE0RF_0RE0RA_1LA0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2781_02 : ~halts (TM_from_str "1RB0LF_0RC1LE_0RD0RB_1LD1LA_0RA0LA_1LC0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_0LD0LB_1RD1RA_0LA0RA_1RC0RG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2781_03 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD0RB_1RE1LA_1LC0LG_1RD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD0LB_1LE1RA_1RC0RG_1LD0RD_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2781_04 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD1LC_1LE0RC_1LG1LA_1LC0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD1RC_1RE0LC_1RG1RA_1RC0RE_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2781_05 : ~halts (TM_from_str "1RB0LF_1LB0RC_1RE0LD_1LA1RG_1RD1RB_1RA0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0LC_1LE0RD_1RA1LG_1LD1LB_1LA0RF_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2781_06 : ~halts (TM_from_str "1RB0LF_1LC0LC_0LF1RD_1RG1LE_---0LB_1LD0LG_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RC_0RF1LD_1LG1RE_---0RB_1RD0RG_0LA0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2781_07 : ~halts (TM_from_str "1RB0LF_1LC0LC_1RB1LD_1RE1RA_1RA0RD_---1LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RC_1LB1RD_1LE1LA_1LA0LD_---1RG_0RC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2781_08 : ~halts (TM_from_str "1RB0LF_1LC0LC_1RB1LD_1RE1RA_1RC0RD_---1LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RC_1LB1RD_1LE1LA_1LC0LD_---1RG_0RC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2781_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LG0LD_1LA0LA_1RB1RF_1RB0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RG0RD_1RA0RA_1LB1LF_1LB0RC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2781_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LB_1LA---_0RB1LA_1LG0LE_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0RB_1RA---_0LB1RA_1RG0RE_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2781_11 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LD1LC_0LE1LG_0RA1RF_1RE1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_1RD1RC_0RE1RG_0LA1LF_1LE1RD_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2781_12 : ~halts (TM_from_str "1RB0LF_1LC1LE_1RG0RD_1LE1RE_1LA1RC_1RA1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RE_1LG0LD_1RE1LE_1RA1LC_1LA1RA_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2781_13 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LD0LC_0LE0LD_1RE0RB_---1LG_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1RD0RC_0RE0RD_1LE0LB_---1RG_0LG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2781_14 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LD0LD_0LE0LC_1RE0RB_0LG1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1RD0RD_0RE0RC_1LE0LB_0RG1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2781_15 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA1LC_1RB0RE_0LE0RC_---0LG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RA1RC_1LB0LE_0RE0LC_---0RG_1LB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2781_16 : ~halts (TM_from_str "1RB0LF_1LC1RF_0LE1LD_1LB---_0RA0LC_0LG0RB_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_0RE1RD_1RB---_0LA0RC_0RG0LB_1LE0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2781_17 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RE0LD_1LC0LC_1RA0RF_1LG1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1LE0RD_1RC0RC_1LA0LF_1RG1LE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2781_18 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RG_0RF1LE_1LA0LF_1LG0LD_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD0LG_0LF1RE_1RA0RF_1RG0RD_1LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2781_19 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE0RF_1RD1LF_1RE0LA_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_1RE0LF_1LD1RF_1LE0RA_1LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2781_20 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1RE1LG_1LF0LG_0LG1LF_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_1LE1RG_1RF0RG_0RG1RF_0LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2781_21 : ~halts (TM_from_str "1RB0LF_1RC0LB_1RD1RE_1RE---_1LA0RA_1RG1LF_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RB_1LD1LE_1LE---_1RA0LA_1LG1RF_0RF0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2781_22 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD0RG_1RE1RB_1LA1LB_0RE1RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_1LD0LG_1LE1LB_1RA1RB_0LE1LD_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2781_23 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RG_0LA0RE_1LD---_1LA1RC_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0LG_0RA0LE_1RD---_1RA1LC_0LD0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2781_24 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LC0LD_1LE0RB_0RA1LG_1LA0LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RC0RD_1RE0LB_0LA1RG_1RA0RD_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
