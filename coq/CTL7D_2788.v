(* CTL7D_2788.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2788) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2788_00 : ~halts (TM_from_str "1RB0RF_0LC0LA_1RD0LC_1RE1RF_1LB0RG_0LE1RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RA_1LD0RC_1LE1LF_1RB0LG_0RE1LE_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2788_01 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LA1RD_1LD1LA_0RG1RA_---0LB_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LE_1RA1LD_1RD1RA_0LG1LA_---0RB_0LD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2788_02 : ~halts (TM_from_str "1RB0RF_0LC1LC_0LD1LB_1RE0RG_1RD0RA_---1RD_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RC_0RD1RB_1LE0LG_1LD0LA_---1LD_0RC1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2788_03 : ~halts (TM_from_str "1RB0RF_0LC1LE_---1RD_1LE1RG_1LA0LF_1RG0LG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RE_---1LD_1RE1LG_1RA0RF_1LG0RG_0LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2788_04 : ~halts (TM_from_str "1RB0RF_0LC1RB_1RD1LC_1RG1LE_---0LF_0RB0LD_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LB_1LD1RC_1LG1RE_---0RF_0LB0RD_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2788_05 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0RC_1LE1RE_0LE0LF_1RA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_0LD0LC_1RE1LE_0RE0RF_1LA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2788_06 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1RA_1LE1LD_0RC0LE_1RG1RF_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD1LA_1RE1RD_0LC0RE_1LG1LF_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2788_07 : ~halts (TM_from_str "1RB0RF_0RC0LC_1LD0LE_1LB---_1RF0LG_1RA1RE_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RC_1RD0RE_1RB---_1LF0RG_1LA1LE_0LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2788_08 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1RF_1LE0LE_1RB0LD_0LG0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD1LF_1RE0RE_1LB0RD_0RG0RD_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2788_09 : ~halts (TM_from_str "1RB0RF_0RC0RC_1LD1RA_1LE1LA_1RA0LD_0RG1LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LC_1RD1LA_1RE1RA_1LA0RD_0LG1RA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2788_10 : ~halts (TM_from_str "1RB0RF_1LC---_0LF1LD_1LE0RG_1RA0LB_0RD0LC_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RF1RD_1RE0LG_1LA0RB_0LD0RC_1LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2788_11 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LD0LC_0LE1LG_1RF---_1RA1RF_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1RD0RC_0RE1RG_1LF---_1LA1LF_1LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2788_12 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LA0LD_0RB0LF_1RB1RA_0RG0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RA0RD_0LB0RF_1LB1LA_0LG0RF_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2788_13 : ~halts (TM_from_str "1RB0RF_1LC0RF_---0LD_1LE1LG_1RA1LA_1RA0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---0RD_1RE1RG_1LA1RA_1LA0RG_1RF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2788_14 : ~halts (TM_from_str "1RB0RF_1LC1LB_---0LD_1RE0LG_0LF0LF_1RA1LF_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_---0RD_1LE0RG_0RF0RF_1LA1RF_1RD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2788_15 : ~halts (TM_from_str "1RB0RF_1LC1LD_---0RB_0LE1LD_1RF1LA_0RG0LB_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_---0LB_0RE1RD_1LF1RA_0LG0RB_1RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2788_16 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA1LD_0LE0LC_0LB0LG_0RA1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA1RD_0RE0RC_0RB0RG_0LA1LB_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2788_17 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RG---_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LG---_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2788_18 : ~halts (TM_from_str "1RB0RF_1LC1RB_---1LD_0LE1LG_0RF1LD_1RG0LA_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LB_---1RD_0RE1RG_0LF1RD_1LG0RA_1RB0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2788_19 : ~halts (TM_from_str "1RB0RF_1LC1RB_1RA1LD_1LE0LC_1LC0RB_0LA0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LB_1LA1RD_1RE0RC_1RC0LB_0RA0LG_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2788_20 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RA0LD_0LE0LG_1LF1RB_1RA---_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1LA0RD_0RE0RG_1RF1LB_1LA---_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2788_21 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LB_0RA1RE_1LE0LA_1RG---_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0RD0RB_0LA1LE_1RE0RA_1LG---_0LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2788_22 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LE0LD_1LE---_0LF1LB_1RG0LC_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1RE0RD_1RE---_0RF1RB_1LG0RC_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2788_23 : ~halts (TM_from_str "1RB0RF_1RC1LF_1LD1LA_1LE0LD_0RC1LE_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RF_1RD1RA_1RE0RD_0LC1RE_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2788_24 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LD1RA_0LE0RB_0LA1LE_0LE1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LD_1RD1LA_0RE0LB_0RA1RE_0RE1LG_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
