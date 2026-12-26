(* CTL7D_1156.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1156) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1156_00 : ~halts (TM_from_str "1RB0RB_1RC0LF_1RD1RA_0RE1RE_1RF---_1LB1LG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1LD1LA_0LE1LE_1LF---_1RB1RG_1RB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1156_01 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LB0LF_1RG1RE_0LC0LF_1LD1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LD_1RB0RF_1LG1LE_0RC0RF_1RD1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1156_02 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LD0RG_1LE0LD_1RF0LD_0RA0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LD_1RD0LG_1RE0RD_1LF0RD_0LA0LE_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1156_03 : ~halts (TM_from_str "1RB0RB_1RC1LB_1LD1RA_---0LE_1LG0LF_0RG0LD_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RB_1RD1LA_---0RE_1RG0RF_0LG0RD_1LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1156_04 : ~halts (TM_from_str "1RB0RB_1RC1LB_1LD1RA_1RE0LD_1LF0RC_1LG0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RB_1RD1LA_1LE0RD_1RF0LC_1RG0RF_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1156_05 : ~halts (TM_from_str "1RB0RB_1RC1LE_1LD1RC_1LF1LB_1RA0LD_1RD1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_1RD1LC_1RF1RB_1LA0RD_1LD1RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1156_06 : ~halts (TM_from_str "1RB0RB_1RC1RD_1LD0RA_1LE0LC_0RF1LD_1LA1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LD_1RD0LA_1RE0RC_0LF1RD_1RA1LG_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1156_07 : ~halts (TM_from_str "1RB0RC_0LC---_1LD1LC_0LE0RF_0RF1RF_1RG0LA_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1RD1RC_0RE0LF_0LF1LF_1LG0RA_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1156_08 : ~halts (TM_from_str "1RB0RC_0LC0RA_1RE1LD_1LC0LG_---1RF_1RB0LE_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LA_1LE1RD_1RC0RG_---1LF_1LB0RE_1LF1RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1156_09 : ~halts (TM_from_str "1RB0RC_0LC0RC_1RE1RD_1LE---_0RG0LF_1LB0LA_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LC_1LE1LD_1RE---_0LG0RF_1RB0RA_1LF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1156_10 : ~halts (TM_from_str "1RB0RC_0LC1LC_1RD1LC_1RG1LE_---0LF_0RB0LD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RC_1LD1RC_1LG1RE_---0RF_0LB0RD_1LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1156_11 : ~halts (TM_from_str "1RB0RC_0LC1RF_1RA1LD_0LE1LC_1LA1RB_1RG0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LF_1LA1RD_0RE1RC_1RA1LB_1LG0LB_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1156_12 : ~halts (TM_from_str "1RB0RC_0RC---_1LD0RF_0LE0RA_0LF1LC_1LG0LA_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1RD0LF_0RE0LA_0RF1RC_1RG0RA_1LD0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1156_13 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0RE_0RE1LE_1LF1RA_1LG1RG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1LD0LE_0LE1RE_1RF1LA_1RG1LG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1156_14 : ~halts (TM_from_str "1RB0RC_0RC0RG_1LD1RF_0LE---_1RC1LE_1RA0LG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LG_1RD1LF_0RE---_1LC1RE_1LA0RG_0LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1156_15 : ~halts (TM_from_str "1RB0RC_1LA---_0RD1LC_0LE1LD_1RF0LF_1RG1LA_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0LD1RC_0RE1RD_1LF0RF_1LG1RA_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1156_16 : ~halts (TM_from_str "1RB0RC_1LA0RA_1LD1RD_1LE0LB_0LF0LC_0LB0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LA_1RD1LD_1RE0RB_0RF0RC_0RB0RG_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1156_17 : ~halts (TM_from_str "1RB0RC_1LA1LD_1RF1LD_0LE1LC_0LB1LB_---1RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RD_1LF1RD_0RE1RC_0RB1RB_---1LG_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1156_18 : ~halts (TM_from_str "1RB0RC_1LB1LC_1LD0LB_1RE1RA_1RG0RF_0RD1LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1RC_1RD0RB_1LE1LA_1LG0LF_0LD1RF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1156_19 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1RA_1RE0LE_1LF1LE_1RA0LG_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0LD1LA_1LE0RE_1RF1RE_1LA0RG_0RE1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1156_20 : ~halts (TM_from_str "1RB0RC_1LC---_1RD1RC_1LE1RA_1RF0LE_1LG0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LD1LC_1RE1LA_1LF0RE_1RG0LD_0RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1156_21 : ~halts (TM_from_str "1RB0RC_1LC0LC_1RD0LB_0RF1RE_0LA0RG_1LB---_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RC_1LD0RB_0LF1LE_0RA0LG_1RB---_0RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1156_22 : ~halts (TM_from_str "1RB0RC_1LC0LC_1RE0LD_0LE0LA_0RF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RC_1LE0RD_0RE0RA_0LF0LA_1RB0RG_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1156_23 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RA1RD_0RE0LD_1LB1RF_0LA---_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LA1LD_0LE0RD_1RB1LF_0RA---_1LG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1156_24 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RD0LB_1RA1RE_0LE1RF_0RC---_1LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LD0RB_1LA1LE_0RE1LF_0LC---_1RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
