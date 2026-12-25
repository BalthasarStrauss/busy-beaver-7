(* CTL7D_090.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 90) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_00 : ~halts (TM_from_str "1RB0RC_1LC---_0RD0LD_1RE1LF_1RA0LG_1RG0RE_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0LD0RD_1LE1RF_1LA0RG_1LG0LE_0RE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_01 : ~halts (TM_from_str "1RB0RC_1LC---_1RE1LD_1RA0LG_1RF0LC_0RD1RF_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LE1RD_1LA0RG_1LF0RC_0LD1LF_1RE1RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_090_02 : ~halts (TM_from_str "1RB0RC_1LC0LA_1RA0LD_0RB1LE_1LD0LF_1RB0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RA_1LA0RD_0LB1RE_1RD0RF_1LB0RG_---0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_03 : ~halts (TM_from_str "1RB0RC_1LC0LC_1RA0LD_0RE1LG_0RF---_0RB1RC_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RC_1LA0RD_0LE1RG_0LF---_0LB1LC_1RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_04 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0LF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0RF1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_05 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_06 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE1LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_07 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA1RD_0RG1LE_---0LF_0LG1LB_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA1LD_0LG1RE_---0RF_0RG1RB_0RC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_08 : ~halts (TM_from_str "1RB0RC_1LC0LE_0RB0RD_1RE1LB_1LF0RG_0RE0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_0LB0LD_1LE1RB_1RF0LG_0LE0RB_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_09 : ~halts (TM_from_str "1RB0RC_1LC0LF_0RD0LD_1RE0LF_1RA---_1RD0LG_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_0LD0RD_1LE0RF_1LA---_1LD0RG_1LA1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_090_10 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD0LB_1LA0RE_1RA1RG_1LB1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LD0RB_1RA0LE_1LA1LG_1RB1LA_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_11 : ~halts (TM_from_str "1RB0RC_1LC0RA_0LF1RD_1RF1LE_0LD0LE_0LG---_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0RF1LD_1LF1RE_0RD0RE_0RG---_1RA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_12 : ~halts (TM_from_str "1RB0RC_1LC0RA_0LG1RD_0RF1LE_0LD0LE_1LA---_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0RG1LD_0LF1RE_0RD0RE_1RA---_0RC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_13 : ~halts (TM_from_str "1RB0RC_1LC0RA_0LG1RD_0RF1LE_0LD0LE_1LA---_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0RG1LD_0LF1RE_0RD0RE_1RA---_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_14 : ~halts (TM_from_str "1RB0RC_1LC0RA_0LG1RD_0RF1LE_0LD0LE_1LA---_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0RG1LD_0LF1RE_0RD0RE_1RA---_0RG1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_15 : ~halts (TM_from_str "1RB0RC_1LC0RA_0LG1RD_0RF1LE_0LD0LE_1LA---_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0RG1LD_0LF1RE_0RD0RE_1RA---_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_16 : ~halts (TM_from_str "1RB0RC_1LC0RA_1LA1RD_0RC0LE_1LD1RF_1LF0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1RA1LD_0LC0RE_1RD1LF_1RF0RG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_17 : ~halts (TM_from_str "1RB0RC_1LC0RA_1LA1RD_0RC1LE_0RG0LF_0LD---_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1RA1LD_0LC1RE_0LG0RF_0RD---_1RD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_18 : ~halts (TM_from_str "1RB0RC_1LC0RA_1LA1RD_0RC1LE_1RF0LF_0LD0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1RA1LD_0LC1RE_1LF0RF_0RD0RG_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_19 : ~halts (TM_from_str "1RB0RC_1LC0RA_1LF0LD_0LE0LB_0RC1LD_0RG0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1RF0RD_0RE0RB_0LC1RD_0LG0RG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_20 : ~halts (TM_from_str "1RB0RC_1LC0RA_1LF1RD_0RC0LE_1LD1RC_1RB0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1RF1LD_0LC0RE_1RD1LC_1LB0RG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_21 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RA0LD_0LE0LG_0RC1LF_0LE0LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LA0RD_0RE0RG_0LC1RF_0RE0RB_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_22 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RA0LD_0LE1LG_0RC1LF_0LE0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LA0RD_0RE1RG_0LC1RF_0RE0RB_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_23 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RA0LD_0RE0LE_0LF---_0LG0LB_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LA0RD_0LE0RE_0RF---_0RG0RB_0LC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_090_24 : ~halts (TM_from_str "1RB0RC_1LC0RB_1RD1RA_1RE1LF_0LD---_1LG0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_1LD1LA_1LE1RF_0RD---_1RG0RG_0LA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
