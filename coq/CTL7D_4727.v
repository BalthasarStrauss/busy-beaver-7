(* CTL7D_4727.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4727) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4727_00 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RD_0RF0LA_1LA0LA_1RG0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LD_0LF0RA_1RA0RA_1LG0RE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4727_01 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD0RE_1LA0RC_1LB1LF_0LD1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1LD0LE_1RA0LC_1RB1RF_0RD1RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4727_02 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LD0RB_1RE1LA_1LG1RA_1LA0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RD0LB_1LE1RA_1RG1LA_1RA0RE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4727_03 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD1RB_1LD1LE_0RC1LG_0LA1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD1LB_1RD1RE_0LC1RG_0RA1RF_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4727_04 : ~halts (TM_from_str "1RB0LF_1LC---_1RD1LB_0RD1RE_1LA0RD_0LF1LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LD1RB_0LD1LE_1RA0LD_0RF1RG_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4727_05 : ~halts (TM_from_str "1RB0LF_1LC---_1RF0RD_1RC0LE_1LD0LG_1RE0RD_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LF0LD_1LC0RE_1RD0RG_1LE0LD_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4727_06 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LA_1RF0RE_1LG0RD_1LG1RE_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD1RA_1LF0LE_1RG0LD_1RG1LE_1RC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4727_07 : ~halts (TM_from_str "1RB0LF_1RC1LC_1LD1RA_1RA1LE_0LG1LD_0RA1LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_1RD1LA_1LA1RE_0RG1RD_0LA1RF_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4727_08 : ~halts (TM_from_str "1RB0LF_1RC1RA_0LD0LG_0LE1LD_1LA---_0RB1LF_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_0RD0RG_0RE1RD_1RA---_0LB1RF_1LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4727_09 : ~halts (TM_from_str "1RB0LF_1RC1RA_0LD0RG_0LE1LD_1LF0RF_0RA1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_0RD0LG_0RE1RD_1RF0LF_0LA1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4727_10 : ~halts (TM_from_str "1RB0LG_0LC---_0RE1RD_1RE1RF_1LF0RD_1RD1LA_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_0LE1LD_1LE1LF_1RF0LD_1LD1RA_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4727_11 : ~halts (TM_from_str "1RB0LG_0RC1RA_0RD0RC_0RE---_1LE1LF_1LA1LC_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_0LD0LC_0LE---_1RE1RF_1RA1RC_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4727_12 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LB1LD_1LA0RE_1LB0RF_1RE0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0RB1RD_1RA0LE_1RB0LF_1LE0RF_0LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4727_13 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LF1LD_0RE0LC_1RA1RB_0LE0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RF1RD_0LE0RC_1LA1LB_0RE0RA_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4727_14 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RA_---0RE_0RG1LF_1LE1LC_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LA_---0LE_0LG1RF_1RE1RC_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4727_15 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_0LG1LE_---1LF_1LA0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_0RG1RE_---1RF_1RA0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4727_16 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB1LD_1LE0RF_1RF1LG_0LC0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0LB1RD_1RE0LF_1LF1RG_0RC0RF_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4727_17 : ~halts (TM_from_str "1RB0RB_0RC1LE_1RD0LB_1LB1RC_1LF1LG_---0RC_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RE_1LD0RB_1RB1LC_1RF1RG_---0LC_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4727_18 : ~halts (TM_from_str "1RB0RC_1LA---_1RE1LD_1RA0LE_1LF0RD_1LG1LF_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1LE1RD_1LA0RE_1RF0LD_1RG1RF_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4727_19 : ~halts (TM_from_str "1RB0RC_1LC---_1LE0RD_0LE0LC_1RF1LC_1RA0RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1RE0LD_0RE0RC_1LF1RC_1LA0LG_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4727_20 : ~halts (TM_from_str "1RB0RC_1RC1LF_1LA0LD_0RE1LC_1LD1RE_1RG1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RF_1RA0RD_0LE1RC_1RD1LE_1LG1LF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4727_21 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LA0LD_0RE1LC_1LD1RE_1RG0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LF_1RA0RD_0LE1RC_1RD1LE_1LG0RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4727_22 : ~halts (TM_from_str "1RB0RD_0LC1RA_1LA1LD_0LC1LE_0LG1LF_---1LC_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LA_1RA1RD_0RC1RE_0RG1RF_---1RC_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4727_23 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RE1RA_1LA---_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_1LE1LA_1RA---_0LE0LF_1RG0RC_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4727_24 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF0RB_1RG1RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_0LF0LB_1LG1LC_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
