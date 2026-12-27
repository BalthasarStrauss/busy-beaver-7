(* CTL7D_4606.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4606) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4606_00 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LC0LD_0RA0LF_0LA1LE_---0RG_0RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RC0RD_0LA0RF_0RA1RE_---0LG_0LG1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4606_01 : ~halts (TM_from_str "1RB0LE_0RC1RB_0LD1RF_1LA1LG_1LF---_1LD0LB_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0RD1LF_1RA1RG_1RF---_1RD0RB_0RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4606_02 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RC_0LA1LA_0LB1LF_1LG0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LC_0RA1RA_0RB1RF_1RG0RD_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4606_03 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LD0LC_1RD0RA_1LC1LE_0RG1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0RD0RC_1LD0LA_1RC1RE_0LG1LA_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4606_04 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1LC_0RE0RG_1LF0LC_1RC1LA_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD1RC_0LE0LG_1RF0RC_1LC1RA_1RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4606_05 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD0RE_1LA0RC_1LB1LF_0LD0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1LD0LE_1RA0LC_1RB1RF_0RD0RG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4606_06 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD0RE_1LA0RC_1LB1LF_0LD1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1LD0LE_1RA0LC_1RB1RF_0RD1RG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4606_07 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD0RE_1LA0RC_1LB1LF_0LD1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1LD0LE_1RA0LC_1RB1RF_0RD1RG_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4606_08 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD0RE_1LA0RC_1LB1LF_0LD1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1LD0LE_1RA0LC_1RB1RF_0RD1RG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4606_09 : ~halts (TM_from_str "1RB0LE_1RC1RC_1LD1RA_1LF1LE_0RB0LD_1RG0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_1RD1LA_1RF1RE_0LB0RD_1LG0LC_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4606_10 : ~halts (TM_from_str "1RB0LF_0LC0RG_---1RD_0LE0RB_1LF1LE_1RG0LG_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_---1LD_0RE0LB_1RF1RE_1LG0RG_1LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4606_11 : ~halts (TM_from_str "1RB0LF_0LC1RF_---1LD_0RE1LD_1LE1LA_0RD0LG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LF_---1RD_0LE1RD_1RE1RA_0LD0RG_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4606_12 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD1LB_1LA1RE_1RD0LB_1LE1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD1RB_1RA1LE_1LD0RB_1RE1RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4606_13 : ~halts (TM_from_str "1RB0LF_1LC1RB_0RA1LD_1LE0LC_1RF0RD_1RE1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_0LA1RD_1RE0RC_1LF0LD_1LE1LG_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4606_14 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD0RE_1LE1LG_0LA1LA_---1LE_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_1LD0LE_1RE1RG_0RA1RA_---1RE_0LC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4606_15 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD1RA_1LE---_0LG0RA_1RE1LF_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_1LD1LA_1RE---_0RG0LA_1LE1RF_1LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4606_16 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD---_1LE0RA_0RE1LF_1RG0LE_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_0LD---_1RE0LA_0LE1RF_1LG0RE_1LE1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4606_17 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LC_0LE0RG_0LF0LC_1RG---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RC_0RE0LG_0RF0RC_1LG---_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4606_18 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD1LC_1RE0RA_1RF0LD_---1RD_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD1RC_1LE0LA_1LF0RD_---1LD_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4606_19 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RG_1RD0LE_---1LF_1RB1LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD1LG_1LD0RE_---1RF_1LB1RD_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4606_20 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_1LB0LE_---1LF_1RE1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_1RB0RE_---1RF_1LE1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4606_21 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD---_0LE0LD_0RF1RA_1LA1RB_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD---_0RE0RD_0LF1LA_1RA1LB_0RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4606_22 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD0RD_1LE0LF_1RA0LC_0LB0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LC_1RD0LD_1RE0RF_1LA0RC_0RB0RG_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4606_23 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RD0LC_1LE1RA_0LF1LE_0RB0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1LD0RC_1RE1LA_0RF1RE_0LB0RG_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4606_24 : ~halts (TM_from_str "1RB0RB_1RC1LB_1LD1RA_1LE0LD_1LF1LE_1RC0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RB_1RD1LA_1RE0RD_1RF1RE_1LC0RG_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
