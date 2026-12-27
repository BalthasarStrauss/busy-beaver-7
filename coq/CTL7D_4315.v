(* CTL7D_4315.v — 24 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4315) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4315_00 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD1LC_1LE---_0LF0LC_1RF0RG_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD1RC_1RE---_0RF0RC_1LF0LG_0RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4315_01 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0LC_1RD1LE_1LG1RF_0RB0RA_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD0RC_1LD1RE_1RG1LF_0LB0LA_0RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4315_02 : ~halts (TM_from_str "1RB1RF_1RC0LB_1RD0LC_1RE0RA_1LF1RC_1RG1LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1LD0RC_1LE0LA_1RF1LC_1LG1RB_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4315_03 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0RE_1LF1LC_---0LD_1RB0RD_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD0LE_1RF1RC_---0RD_1LB0LD_1LA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4315_04 : ~halts (TM_from_str "1RB1RG_0LC---_0RG1LD_0LE0LF_1RE1RA_0LD1LF_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_0LG1RD_0RE0RF_1LE1LA_0RD1RF_1LC0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4315_05 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RD1LA_1RE1LE_1RA0RF_1RD0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_1LD1RA_1LE1RE_1LA0LF_1LD0RF_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4315_06 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RD1LA_1RE1RE_1RA0RF_1RD0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_1LD1RA_1LE1LE_1LA0LF_1LD0RF_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4315_07 : ~halts (TM_from_str "1RB1RG_0LC1RG_1LE0RD_1LB---_1RF0LE_1RA1RD_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LG_1RE0LD_1RB---_1LF0RE_1LA1LD_0RF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4315_08 : ~halts (TM_from_str "1RB1RG_0LC1RG_1LE0RD_1LB---_1RF0LE_1RA1RD_0RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LG_1RE0LD_1RB---_1LF0RE_1LA1LD_0LE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4315_09 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LD0LG_0LE0RF_1LF1LD_1RA0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1RD0RG_0RE0LF_1RF1RD_1LA0RC_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4315_10 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LD0LG_0LE0RF_1LF1RC_1RA0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1RD0RG_0RE0LF_1RF1LC_1LA0RC_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4315_11 : ~halts (TM_from_str "1RB1RG_0RC1LF_0RD0LA_1LE0RB_1LA---_0LE1LB_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RF_0LD0RA_1RE0LB_1RA---_0RE1RB_1RG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4315_12 : ~halts (TM_from_str "1RB1RG_1LC0LA_0LD0LC_0LE0LF_1RE1LF_1RB0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_0RD0RC_0RE0RF_1LE1RF_1LB0RA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4315_13 : ~halts (TM_from_str "1RB1RG_1LC0LB_---1RD_1LE1LD_1RF0LE_1RA1RA_0RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_---1LD_1RE1RD_1LF0RE_1LA1LA_0LE0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4315_14 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD1LC_1RE0LD_1RA1RF_---1RG_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1RD1RC_1LE0RD_1LA1LF_---1LG_1RF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4315_15 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RD0LD_0RB1LE_0LA0LC_1RD1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1LD0RD_0LB1RE_0RA0RC_1LD1LA_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4315_16 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RE1LD_0LB0LC_0RF1RA_---1RE_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_1LE1RD_0RB0RC_0LF1LA_---1LE_0RB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4315_17 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LF0LD_1LE0LE_0RB0RA_0LD0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0RF0RD_1RE0RE_0LB0LA_0RD0RA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4315_18 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LC_1LE1RA_1RF1LE_1RA1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD0RC_1RE1LA_1LF1RE_1LA1RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4315_19 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD0RD_0RA1LE_1RC0LF_1LC1LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD0LD_0LA1RE_1LC0RF_1RC1RC_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4315_20 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD---_1LE0LE_1RF0LD_1RG0RE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD---_1RE0RE_1LF0RD_1LG0LE_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4315_21 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD0LC_1RE1LE_1LF---_1LA1LG_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_0LD0RC_1LE1RE_1RF---_1RA1RG_0RF0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4315_22 : ~halts (TM_from_str "1RB1RG_1RC1LB_1RD0LE_1LE0RF_0LB1LE_1RA0RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_1LD0RE_1RE0LF_0RB1RE_1LA0LE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4315_23 : ~halts (TM_from_str "1RB1RG_1RC1RD_1RD0LF_1RE0RC_1LF0RA_1LC0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1LD0RF_1LE0LC_1RF0LA_1RC0RC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
