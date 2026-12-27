(* CTL7D_2461.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2461) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2461_00 : ~halts (TM_from_str "1RB---_1RC0RD_1RD0RB_1RE0LE_1LF1RA_1RC0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1LD0LB_1LE0RE_1RF1LA_1LC0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2461_01 : ~halts (TM_from_str "1RB---_1RC0RE_1LC1LD_1LG0LE_1RF0LG_0RG0RA_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RC1RD_1RG0RE_1LF0RG_0LG0LA_1RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2461_02 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0LG_0LE1LD_1RA1LG_0RD0RE_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0RD0RG_0RE1RD_1LA1RG_0LD0LE_0LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2461_03 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_1LE0LC_1RC0LD_1LC1RG_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LB_1RE0RC_1LC0RD_1RC1LG_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2461_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RB_1LE0LD_0LF0RF_1RA1LD_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LB_1RE0RD_0RF0LF_1LA1RD_1RD0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2461_05 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LD_1LE0LC_0LF1LD_1RA1RB_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RD_1RE0RC_0RF1RD_1LA1LB_1LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2461_06 : ~halts (TM_from_str "1RB---_1RC1LD_0RD1RF_1LE0LB_1LB0RG_0RA1RG_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_0LD1LF_1RE0RB_1RB0LG_0LA1LG_0LE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2461_07 : ~halts (TM_from_str "1RB---_1RC1LD_1RD0LF_1RE0RC_1LF1RG_1LC0LC_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1LD0RF_1LE0LC_1RF1LG_1RC0RC_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2461_08 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RD_1RF0LE_1LG0RC_1RE0RD_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD0LD_1LF0RE_1RG0LC_1LE0LD_1LB0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2461_09 : ~halts (TM_from_str "1RB---_1RC1RE_0LD1RD_1RB0LB_1LF0LG_0LA1LE_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_0RD1LD_1LB0RB_1RF0RG_0RA1RE_1RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2461_10 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RB_1LE0LG_1LC0LF_1RA1LD_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LB_1RE0RG_1RC0RF_1LA1RD_0RF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2461_11 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RC_0LG1LE_1LB0LF_1RB---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LC_0RG1RE_1RB0RF_1LB---_0LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2461_12 : ~halts (TM_from_str "1RB0LA_0LB0LC_1LA1RD_1RE---_0RF0RE_0RG1LA_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RB0RC_1RA1LD_1LE---_0LF0LE_0LG1RA_1LC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2461_13 : ~halts (TM_from_str "1RB0LA_0LC1RF_0LD1LC_0RE1LG_0LF0LC_0RA1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LF_0RD1RC_0LE1RG_0RF0RC_0LA1LF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2461_14 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RF_1LE1RG_1LC1LF_1LE1RA_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LF_1RE1LG_1RC1RF_1RE1LA_0LD1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2461_15 : ~halts (TM_from_str "1RB0LA_0RC0LG_0RD0RG_1LD0LE_1LF1RA_0RA---_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RG_0LD0LG_1RD0RE_1RF1LA_0LA---_0RC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2461_16 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD1RF_1LE0LE_1RB0LD_0RG0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD1LF_1RE0RE_1LB0RD_0LG0LA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2461_17 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD0RF_1LD1LA_---0LA_0LD1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD0LF_1RD1RA_---0RA_0RD1LG_0LA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2461_18 : ~halts (TM_from_str "1RB0LA_1LB1RC_0RG1RD_0LE1RE_1RF1LE_1LA0RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB1LC_0LG1LD_0RE1LE_1LF1RE_1RA0LB_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2461_19 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RE0LD_0RE0LF_0LF0RG_1LB1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_1LE0RD_0LE0RF_0RF0LG_1RB1LA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2461_20 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RA0LD_1RE0LE_0RB0LF_1LA0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_0LA0RD_1LE0RE_0LB0RF_1RA0RG_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2461_21 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LA0LC_1RE1RF_0RF1RB_0LB1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1RA0RC_1LE1LF_0LF1LB_0RB1RG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2461_22 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RB1LD_1LC0LE_1RC1RF_1RA0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1LB1RD_1RC0RE_1LC1LF_1LA0LG_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2461_23 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE1LA_0RC0LB_1RF1RG_1RA1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE1RA_0LC0RB_1LF1LG_1LA1RC_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2461_24 : ~halts (TM_from_str "1RB0LA_1LC1RF_1RD1LD_1RE1RA_1LF0RF_0RB1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1LD1RD_1LE1LA_1RF0LF_0LB1LG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
