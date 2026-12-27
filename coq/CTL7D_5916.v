(* CTL7D_5916.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5916) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5916_00 : ~halts (TM_from_str "1RB0RC_0LC1RF_1RD1RC_1LD1LE_---1LF_1LG0RB_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LF_1LD1LC_1RD1RE_---1RF_1RG0LB_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5916_01 : ~halts (TM_from_str "1RB0RC_0RC0LG_1LD1RC_1LE1LF_---0LA_1LB0LD_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RG_1RD1LC_1RE1RF_---0RA_1RB0RD_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5916_02 : ~halts (TM_from_str "1RB0RC_0RC0RB_1LD1RC_1LE0LA_0LG0LF_0RB0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LB_1RD1LC_1RE0RA_0RG0RF_0LB0RA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5916_03 : ~halts (TM_from_str "1RB0RC_0RC0RE_1LD1RC_0RB1LG_1LF0LD_0LA---_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LE_1RD1LC_0LB1RG_1RF0RD_0RA---_1RC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5916_04 : ~halts (TM_from_str "1RB0RC_1LA0RD_1LE1RD_0RE---_1LF1RE_0LB1LG_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LD_1RE1LD_0LE---_1RF1LE_0RB1RG_1RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5916_05 : ~halts (TM_from_str "1RB0RC_1LC---_0RC1LD_1RE0LC_1LF1RF_0LG1RA_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0LC1RD_1LE0RC_1RF1LF_0RG1LA_0RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5916_06 : ~halts (TM_from_str "1RB0RC_1LC---_1RF1RD_1LE0LD_0RA1LG_1LA0RG_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LF1LD_1RE0RD_0LA1RG_1RA0LG_1LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5916_07 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RF0LD_1LE0LE_0RA1RB_---1RG_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LF0RD_1RE0RE_0LA1LB_---1LG_0RE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5916_08 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RA0LD_0RB0LE_0LF1LE_0RG0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_1LA0RD_0LB0RE_0RF1RE_0LG0RE_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5916_09 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LD1RC_1RB1LE_1LG1LF_0RB0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1RD1LC_1LB1RE_1RG1RF_0LB0RD_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5916_10 : ~halts (TM_from_str "1RB0RC_1LC1RF_0RE1LD_0LC1LA_1LC1RE_1RG0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_0LE1RD_0RC1RA_1RC1LE_1LG0LD_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5916_11 : ~halts (TM_from_str "1RB0RC_1RC0LA_1LD0RE_1LF1LB_0LA0LD_0RA1LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RA_1RD0LE_1RF1RB_0RA0RD_0LA1RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5916_12 : ~halts (TM_from_str "1RB0RC_1RC0LG_0RD0LA_0RE0RF_1LF0RB_0LE1RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RG_0LD0RA_0LE0LF_1RF0LB_0RE1LB_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5916_13 : ~halts (TM_from_str "1RB0RC_1RC0LG_0RD0LA_0RE1LF_1LF0RB_0LE1RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RG_0LD0RA_0LE1RF_1RF0LB_0RE1LB_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5916_14 : ~halts (TM_from_str "1RB0RC_1RC0RG_0RD1RA_0LE0RF_1LF0LC_1LA0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LG_0LD1LA_0RE0LF_1RF0RC_1RA0RF_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5916_15 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LB1RC_1LE0RA_1LF---_1LA0LG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RD_1RB1LC_1RE0LA_1RF---_1RA0RG_0LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5916_16 : ~halts (TM_from_str "1RB0RD_0LC0RA_1LF0LD_0RE1LB_1RC1LA_0RB0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LA_1RF0RD_0LE1RB_1LC1RA_0LB0RG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5916_17 : ~halts (TM_from_str "1RB0RD_0RC1LC_1RD0LF_1LE1RC_1RA0LB_1LG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RC_1LD0RF_1RE1LC_1LA0RB_1RG0RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5916_18 : ~halts (TM_from_str "1RB0RD_0RC1RA_1RD---_1LE0RE_1LF0RA_1LG0RA_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LA_1LD---_1RE0LE_1RF0LA_1RG0LA_0RE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5916_19 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RB0RE_1LF0RG_1LE0RA_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LB0LE_1RF0LG_1RE0LA_1LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5916_20 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_1RE0RG_1LF0RA_1LF0RD_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_1LE0LG_1RF0LA_1RF0LD_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5916_21 : ~halts (TM_from_str "1RB0RD_1LC0LD_0RA0LB_0RE---_1LF0RF_0LG1RG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RD_0LA0RB_0LE---_1RF0LF_0RG1LG_1LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5916_22 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RC0LD_1LE0LB_0LF0LG_0RG---_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_0LC0RD_1RE0RB_0RF0RG_0LG---_1RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5916_23 : ~halts (TM_from_str "1RB0RD_1LC0RB_1RF1LD_1LE1RE_0RB0LG_1RA1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LB_1LF1RD_1RE1LE_0LB0RG_1LA1LF_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5916_24 : ~halts (TM_from_str "1RB0RD_1LC0RD_0LC1RA_0RB0RE_1LF---_0LG0RA_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LD_0RC1LA_0LB0LE_1RF---_0RG0LA_1RF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
