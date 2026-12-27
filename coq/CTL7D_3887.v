(* CTL7D_3887.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3887) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3887_00 : ~halts (TM_from_str "1RB1LG_1LC0LF_0LE1LD_1LB1LF_1RA0LA_1RA0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_0RE1RD_1RB1RF_1LA0RA_1LA0LE_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3887_01 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LD_1LE1LA_1RB0LF_0LC0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RD_1RE1RA_1LB0RF_0RC0LE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3887_02 : ~halts (TM_from_str "1RB1LG_1LC1RD_0RD1LA_0RF1LE_0LA0LC_---1RB_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_0LD1RA_0LF1RE_0RA0RC_---1LB_1LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3887_03 : ~halts (TM_from_str "1RB1LG_1RC0LB_0LD1RA_---1LE_1RG0LF_0LB1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RB_0RD1LA_---1RE_1LG0RF_0RB1RD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3887_04 : ~halts (TM_from_str "1RB1LG_1RC0LB_0LD1RA_---1LE_1RG0LF_0RG1LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RB_0RD1LA_---1RE_1LG0RF_0LG1RD_1RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3887_05 : ~halts (TM_from_str "1RB1LG_1RC0RD_0LB0RC_1LE1RB_1LF1LD_1LA0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_0RB0LC_1RE1LB_1RF1RD_1RA0RE_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3887_06 : ~halts (TM_from_str "1RB1LG_1RC0RD_0LD0LC_1RF1LE_1RE1LC_0RA0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_0RD0RC_1LF1RE_1LE1RC_0LA0LB_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3887_07 : ~halts (TM_from_str "1RB1LG_1RC0RF_1RD0LA_1RE0RC_0LB1RB_1LG---_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1LD0RA_1LE0LC_0RB1LB_1RG---_0RB1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3887_08 : ~halts (TM_from_str "1RB1LG_1RC1LC_1LD1RF_---0LE_0LF1RC_1RG0LA_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RC_1RD1LF_---0RE_0RF1LC_1LG0RA_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3887_09 : ~halts (TM_from_str "1RB1LG_1RC1LC_1LD1RG_0LE0LD_1RF1LC_1RE---_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RC_1RD1LG_0RE0RD_1LF1RC_1LE---_0LC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3887_10 : ~halts (TM_from_str "1RB1RA_0LC0RF_1RA0LD_0LE1LD_1LF1LG_1LC1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LF_1LA0RD_0RE1RD_1RF1RG_1RC1LF_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3887_11 : ~halts (TM_from_str "1RB1RA_0LC1RE_1LD0RC_0LE1LB_1RF0RG_1LA---_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_1RD0LC_0RE1RB_1LF0LG_1RA---_1RC0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3887_12 : ~halts (TM_from_str "1RB1RA_0RC0LG_1RD---_1LE0RD_1RF0LD_1RA0RE_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RG_1LD---_1RE0LD_1LF0RD_1LA0LE_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3887_13 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LD1RF_0LE1LE_1LB1LD_0RA0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_1RD1LF_0RE1RE_1RB1RD_0LA0LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3887_14 : ~halts (TM_from_str "1RB1RA_1LC0LF_---1LD_1LE1LG_1RF1LB_1LC0RA_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_---1RD_1RE1RG_1LF1RB_1RC0LA_1RC0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3887_15 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LD1LD_1LE1LG_1LF1LC_1RA1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RD1RD_1RE1RG_1RF1RC_1LA1RG_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3887_16 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LD1LB_1RA1LF_0LG0RD_0LB0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RD1RB_1LA1RF_0RG0LD_0RB0RE_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3887_17 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LF0LD_1RA0LG_0RC1RF_1RA---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RF0RD_1LA0RG_0LC1LF_1LA---_1LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3887_18 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1LA0LC_1RF0RG_1RA0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LD0RD_1RA0RC_1LF0LG_1LA0RA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3887_19 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LF0LD_0LE0LC_1RE0RB_1LD1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1RF0RD_0RE0RC_1LE0LB_1RD1LD_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3887_20 : ~halts (TM_from_str "1RB1RA_1LC1RC_1LD0LC_0RE0LB_1RC1RF_1RD0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LC_1RD0RC_0LE0RB_1LC1LF_1LD0LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3887_21 : ~halts (TM_from_str "1RB1RA_1LC1RE_0LE0LD_1RA1LF_1LA1LG_1LD0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0RE0RD_1LA1RF_1RA1RG_1RD0RC_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3887_22 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD1LD_0LE0RE_1RG1LF_1LC0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_1LD1RD_0RE0LE_1LG1RF_1RC0RB_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3887_23 : ~halts (TM_from_str "1RB1RA_1RC0LF_1RD0LE_1LC1RF_0LB1LC_0RA0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_1LD0RE_1RC1LF_0RB1RC_0LA0LG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3887_24 : ~halts (TM_from_str "1RB1RA_1RC0LF_1RD1RG_1RE---_1LB1LF_0LA1LE_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_1LD1LG_1LE---_1RB1RF_0RA1RE_0RB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
