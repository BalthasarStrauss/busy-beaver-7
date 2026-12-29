(* CTL7D_6188.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6188) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6188_00 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RA0LD_1LE1LF_1RA1LB_0LB---_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_0LA0RD_1RE1RF_1LA1RB_0RB---_1LB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6188_01 : ~halts (TM_from_str "1RB0RE_0RC1RG_0LD---_1LE0LE_0RA0LF_0LD1LA_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LG_0RD---_1RE0RE_0LA0RF_0RD1RA_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6188_02 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LE1LD_1RB1LB_0LF0RF_0RG1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1RE1RD_1LB1RB_0RF0LF_0LG1RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6188_03 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RB0LD_1LB1LD_0RF1LG_---1RG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1LB0RD_1RB1RD_0LF1RG_---1LG_1LA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6188_04 : ~halts (TM_from_str "1RB0RE_1LC0RB_0RD1LA_1LF1RA_0RB0LF_1LG---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_0LD1RA_1RF1LA_0LB0RF_1RG---_0RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6188_05 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LF1LD_1RA---_0RB0RE_1LG0RD_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_0RF1RD_1LA---_0LB0LE_1RG0LD_0RC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6188_06 : ~halts (TM_from_str "1RB0RE_1RC0RE_1LD0RB_0RB0LE_1LG1LF_0LC---_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LE_1RD0LB_0LB0RE_1RG1RF_0RC---_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6188_07 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LD1RC_0RB0LE_1LF1LG_1RB1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_1RD1LC_0LB0RE_1RF1RG_1LB1RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6188_08 : ~halts (TM_from_str "1RB0RF_0LC1RA_0LF1LD_0LE1LC_1LC0RA_1LG1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_0RF1RD_0RE1RC_1RC0LA_1RG1RB_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6188_09 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LC0LD_1LA0LC_0LF1RA_0RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LE_1RC0RD_1RA0RC_0RF1LA_0LA0LG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6188_10 : ~halts (TM_from_str "1RB0RF_1LC0RA_---0LD_1LE1RF_1RF0LG_1RB0RE_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_---0RD_1RE1LF_1LF0RG_1LB0LE_0RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6188_11 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1RC_1LF0LE_1LE0LD_1RA0RG_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RD1LC_1RF0RE_1RE0RD_1LA0LG_1LF0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6188_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RB0LD_0RE0LC_1LF0RA_0LB---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0LB0RD_0LE0RC_1RF0LA_0RB---_1RD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6188_13 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE0LD_0LB0RC_0RA0RF_0LC1RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE0RD_0RB0LC_0LA0LF_0RC1LF_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6188_14 : ~halts (TM_from_str "1RB0RG_1RC1RA_1RD1RD_1RE1RC_1LF1LE_0RA0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1LD1LD_1LE1LC_1RF1RE_0LA0RF_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6188_15 : ~halts (TM_from_str "1RB1LA_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG1RD_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG1LD_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6188_16 : ~halts (TM_from_str "1RB1LA_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG1RD_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG1LD_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6188_17 : ~halts (TM_from_str "1RB1LA_1RC1RC_1LD0RE_1LF1RA_1LG0RC_1LE---_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LC_1RD0LE_1RF1LA_1RG0LC_1RE---_0RD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6188_18 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LD1RC_0RF0LE_1LA1LG_1RB0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LF_1RD1LC_0LF0RE_1RA1RG_1LB0LA_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6188_19 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LD1RC_0RF0LE_1LA1LG_1RB0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LF_1RD1LC_0LF0RE_1RA1RG_1LB0LA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6188_20 : ~halts (TM_from_str "1RB1LB_1RC0LD_0RD1LG_0RE0RC_1LF---_0LF1RB_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RD_0LD1RG_0LE0LC_1RF---_0RF1LB_0LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6188_21 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0RC_0RE1LA_0RF0LE_0LG1RB_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD0LC_0LE1RA_0LF0RE_0RG1LB_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6188_22 : ~halts (TM_from_str "1RB1LC_1RC0LG_0RD0LF_1LE0RB_1LC1LD_1LG1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RG_0LD0RF_1RE0LB_1RC1RD_1RG1LD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6188_23 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD---_0LD1RA_0RF0RE_1RG0LG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RE_1RD---_0RD1LA_0LF0LE_1LG0RG_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6188_24 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0RB_1LE1RC_0RD0LF_0LA0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD0LB_1RE1LC_0LD0RF_0RA0RE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
