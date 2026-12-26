(* CTL7D_1748.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1748) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1748_00 : ~halts (TM_from_str "1RB0LD_1LC0LC_1RE0LD_1LB0LG_0RF0RA_1RA1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RC_1LE0RD_1RB0RG_0LF0LA_1LA1LE_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1748_01 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RC0LD_1RA1LE_1LF0LC_1LB0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LB_0LC0RD_1LA1RE_1RF0RC_1RB0RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1748_02 : ~halts (TM_from_str "1RB0LD_1LC0RC_1RG1LD_1RE0LF_0RA1LF_1RB1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LC_1LG1RD_1LE0RF_0LA1RF_1LB1RA_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1748_03 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LF1LD_1LA0RB_1RB1RF_1LE0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_0RF1RD_1RA0LB_1LB1LF_1RE0RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1748_04 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RD1RA_1LF1LB_---1RC_1RG1LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1LD1LA_1RF1RB_---1LC_1LG1RG_0RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1748_05 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RF1RA_1LC1LE_1RF0LA_1LD0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_1LF1LA_1RC1RE_1LF0RA_1RD0LC_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1748_06 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD1RC_0LG1LE_1RF1LA_1RG0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD1LC_0RG1RE_1LF1RA_1LG0LC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1748_07 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD0RE_1RA0LA_1RF1RG_0LE1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RD0LE_1LA0RA_1LF1LG_0RE1LC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1748_08 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LA0RF_1LA0LE_1LD1LD_1RG---_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0RA0LF_1RA0RE_1RD1RD_1LG---_0LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1748_09 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RG_0LE0LF_1LA1RC_1LD0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0LD0LG_0RE0RF_1RA1LC_1RD0LB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1748_10 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_1RB1LE_0LD1LE_0RG1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_1LB1RE_0RD1RE_0LG1RF_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1748_11 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_1RB1LE_0LD1LE_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_1LB1RE_0RD1RE_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1748_12 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LA_0RF0RC_0LC0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LE_1RA0RA_0LF0LC_0RC0LG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1748_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD1RG_1LE1LA_1LF---_1RB0LF_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_0LD1LG_1RE1RA_1RF---_1LB0RF_1LA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1748_14 : ~halts (TM_from_str "1RB0LD_1RC0RD_0RD0LC_1LE0RA_1LF0RG_1LA0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_0LD0RC_1RE0LA_1RF0LG_1RA0RE_0RD---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1748_15 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LD_1RF0LE_1LD1RC_1RG0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RD_1LF0RE_1RD1LC_1LG0LD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1748_16 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0RF_1LA0LA_1LE1RB_1RE1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD0LF_1RA0RA_1RE1LB_1LE1LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1748_17 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD1RF_1LA0LA_1RB---_1RG1RC_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD1LF_1RA0RA_1LB---_1LG1LC_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1748_18 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RA_1LA0LE_1LD1LD_1LB1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0LA_1RA0RE_1RD1RD_1RB1LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1748_19 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1LG_1LE0LE_1LA0LC_1RF0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1RG_1RE0RE_1RA0RC_1LF0LA_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1748_20 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LF1LE_1RD0LA_---0LG_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RF1RE_1LD0RA_---0RG_0RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1748_21 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RE_---0RE_0LF1LE_1RG0LG_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LE_---0LE_0RF1RE_1LG0RG_0LC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1748_22 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA1LC_0RG1LB_1LD1RF_1RB0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA1RC_0LG1RB_1RD1LF_1LB0LA_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1748_23 : ~halts (TM_from_str "1RB0LD_1RC1RB_0RD0RC_0LE0RE_1LF0RA_1LA1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_0LD0LC_0RE0LE_1RF0LA_1RA1RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1748_24 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RE_1RA0LA_0RF1RG_0LD0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LE_1LA0RA_0LF1LG_0RD0RG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
