(* CTL7D_4970.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4970) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4970_00 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RA0LB_1LE0RC_1RG1LF_0LB---_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_1LA0RB_1RE0LC_1LG1RF_0RB---_0LD0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4970_01 : ~halts (TM_from_str "1RB0RC_1LC1LG_1LD0LB_1RE1LE_1LB0RF_---1RA_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_1RD0RB_1LE1RE_1RB0LF_---1LA_1RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4970_02 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RA1LD_0LC1LE_1LF0RF_---0LG_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LA1RD_0RC1RE_1RF0LF_---0RG_0RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4970_03 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RA1LD_1RE0LG_1RB1LF_---0LC_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LA1RD_1LE0RG_1LB1RF_---0RC_0RE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4970_04 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RD0LC_1LE0RB_0LF0LE_0LG0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LD0RC_1RE0LB_0RF0RE_0RG0RA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4970_05 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RD0LD_1RE0LF_1RB---_1LG0LF_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LD0RD_1LE0RF_1LB---_1RG0RF_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4970_06 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD1LB_1LE1LC_0RF0RG_1LA1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0RD1RB_1RE1RC_0LF0LG_1RA1LA_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4970_07 : ~halts (TM_from_str "1RB0RC_1LC1RF_0RE0LD_1LE1LF_1LA1LG_1LD0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_0LE0RD_1RE1RF_1RA1RG_1RD0RA_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4970_08 : ~halts (TM_from_str "1RB0RC_1RC---_1RD0RG_1LE0RC_1RA0LF_0LE1LD_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1LD0LG_1RE0LC_1LA0RF_0RE1RD_0RB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4970_09 : ~halts (TM_from_str "1RB0RD_0LC---_1RF1LD_1LE0RE_0LC1RG_0RD0LB_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_1LF1RD_1RE0LE_0RC1LG_0LD0RB_0LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4970_10 : ~halts (TM_from_str "1RB0RD_0LC---_1RF1LD_1LE0RE_0LC1RG_0RD0LE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_1LF1RD_1RE0LE_0RC1LG_0LD0RE_0LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4970_11 : ~halts (TM_from_str "1RB0RD_0LC1LC_1LD1LC_1RE0LB_0LB0RF_0RG1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RC_1RD1RC_1LE0RB_0RB0LF_0LG1LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4970_12 : ~halts (TM_from_str "1RB0RD_0LC1LC_1LD1LC_1RE0LB_0LC0RF_0RG1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RC_1RD1RC_1LE0RB_0RC0LF_0LG1LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4970_13 : ~halts (TM_from_str "1RB0RD_0LC1LC_1LD1LC_1RE0LB_0LC0RF_1RG1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RC_1RD1RC_1LE0RB_0RC0LF_1LG1LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4970_14 : ~halts (TM_from_str "1RB0RD_0LC1LC_1LD1LC_1RE0LB_1LC0RF_1RG1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RC_1RD1RC_1LE0RB_1RC0LF_1LG1LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4970_15 : ~halts (TM_from_str "1RB0RD_0LC1RB_0LD1LC_1RE0LE_1RF1LG_1RB0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LB_0RD1RC_1LE0RE_1LF1RG_1LB0RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4970_16 : ~halts (TM_from_str "1RB0RD_0LC1RF_0LA1RC_1LE1RD_1LA0LE_0RC0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LF_0RA1LC_1RE1LD_1RA0RE_0LC0LG_0RB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4970_17 : ~halts (TM_from_str "1RB0RD_0RC---_1RD1RA_0LE1LF_0LG1LC_0LA1LD_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1LD1LA_0RE1RF_0RG1RC_0RA1RD_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4970_18 : ~halts (TM_from_str "1RB0RD_0RC0LE_1LD1RA_0LB---_1RA0LF_1LE1LG_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RE_1RD1LA_0RB---_1LA0RF_1RE1RG_1LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4970_19 : ~halts (TM_from_str "1RB0RD_0RC0RD_0RD0LF_1LE1RA_1LC1LG_1LC1LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LD_0LD0RF_1RE1LA_1RC1RG_1RC1RD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4970_20 : ~halts (TM_from_str "1RB0RD_0RC1LE_1RD0LA_1RE0LA_1LF0LG_---0LB_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RE_1LD0RA_1LE0RA_1RF0RG_---0RB_1LB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4970_21 : ~halts (TM_from_str "1RB0RD_0RC1RG_1LC1RA_1LE0LE_0RF0LD_1RC1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LG_1RC1LA_1RE0RE_0LF0RD_1LC1RG_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4970_22 : ~halts (TM_from_str "1RB0RD_1LC0LC_1RD1LB_0LG0RE_0RF1RD_0LD---_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_1LD1RB_0RG0LE_0LF1LD_0RD---_0RA0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4970_23 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA0LB_1RA0RD_1LF0RD_1LB0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1LA0RB_1LA0LD_1RF0LD_1RB0RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4970_24 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA0LD_1RC0LB_1LF0RA_0LC0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1LA0RD_1LC0RB_1RF0LA_0RC0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
