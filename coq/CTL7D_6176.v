(* CTL7D_6176.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6176) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6176_00 : ~halts (TM_from_str "1RB0RC_1LC---_0LF0LD_1LE0LF_0RA1LE_1RG1LF_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0RF0RD_1RE0RF_0LA1RE_1LG1RF_1LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6176_01 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RC0LB_0RA0LE_0LF0RG_1RD0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_1LC0RB_0LA0RE_0RF0LG_1LD0RC_0LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6176_02 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LD1RE_1LF1LA_0RB0RE_1LF0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RD_1RD1LE_1RF1RA_0LB0LE_1RF0RG_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6176_03 : ~halts (TM_from_str "1RB0RC_1RC1LB_1LD1RF_1LA1LE_0RC0LD_0RG1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RB_1RD1LF_1RA1RE_0LC0RD_0LG1LA_---0RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6176_04 : ~halts (TM_from_str "1RB0RD_0LC1RD_1LE0RD_1LC1RA_0RB1LF_0LG1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LD_1RE0LD_1RC1LA_0LB1RF_0RG1RC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6176_05 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE0RD_0RF0LG_0RB1RD_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE0LD_0LF0RG_0LB1LD_1RG1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6176_06 : ~halts (TM_from_str "1RB0RD_1RC---_1LC0RA_0RE0LB_0RF0LC_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RC0LA_0LE0RB_0LF0RC_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6176_07 : ~halts (TM_from_str "1RB0RD_1RC0RC_1LC0RA_1RE0RB_1LF---_1LG0LF_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LC_1RC0LA_1LE0LB_1RF---_1RG0RF_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6176_08 : ~halts (TM_from_str "1RB0RE_1LB1LC_0LD0RA_0RA1LE_0LG1LF_1RC---_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB1RC_0RD0LA_0LA1RE_0RG1RF_1LC---_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6176_09 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RE0LD_0LC0LF_1RA0RG_0LB0RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0LE0RD_0RC0RF_1LA0LG_0RB0LC_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6176_10 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LF_1LC0RA_0RG0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_1RA1RF_1RC0LA_0LG0RF_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6176_11 : ~halts (TM_from_str "1RB0RF_0LC1RA_0LF1LD_0LE1LC_1LA0RA_1LG1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_0RF1RD_0RE1RC_1RA0LA_1RG1RB_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6176_12 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RA0LD_1LE1LF_1RB1LB_1RB1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LA0RD_1RE1RF_1LB1RB_1LB1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6176_13 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LG0LD_0RE1LB_1RA---_0RD1RG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_0RG0RD_0LE1RB_1LA---_0LD1LG_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6176_14 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RC_0RA0LE_0LE1RB_1RC0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LC_0LA0RE_0RE1LB_1LC0RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6176_15 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RB_0LF1LE_1LG1RF_0RA0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LB_0RF1RE_1RG1LF_0LA0RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6176_16 : ~halts (TM_from_str "1RB0RG_0LC1RA_1LD0LD_0RE1LC_0RF1RE_1LA1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_1RD0RD_0LE1RC_0LF1LE_1RA1LA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6176_17 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD---_0LD1RA_1LE0RF_1LC1LD_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD---_0RD1LA_1RE0LF_1RC1RD_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6176_18 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RF_1RA0LE_1RF0LB_0LA1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD0LF_1LA0RE_1LF0RB_0RA1LD_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6176_19 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0LE_0RA0LE_---1LF_1LD0LF_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0RE_0LA0RE_---1RF_1RD0RF_0RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6176_20 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LA1LD_1LA0LG_0RF1LE_---1RG_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LE_0RA1RD_1RA0RG_0LF1RE_---1LG_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6176_21 : ~halts (TM_from_str "1RB1LB_0RC1LA_0LD0RE_1LD0LA_0RF1RG_1LC---_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RA_0RD0LE_1RD0RA_0LF1LG_1RC---_1LE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6176_22 : ~halts (TM_from_str "1RB1LC_0RC---_1RD0RG_1LE1LA_1LF0RE_0LF1RA_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1LD0LG_1RE1RA_1RF0LE_0RF1LA_0LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6176_23 : ~halts (TM_from_str "1RB1LC_1LC0LG_0RD1RC_0RE0RD_1RF1LG_1LG---_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RG_0LD1LC_0LE0LD_1LF1RG_1RG---_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6176_24 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LB0LD_1RD1RA_1RF1RG_1LA0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0RB0RD_1LD1LA_1LF1LG_1RA0RG_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
