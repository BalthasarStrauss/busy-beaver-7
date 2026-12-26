(* CTL7D_1271.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1271) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1271_00 : ~halts (TM_from_str "1RB0RE_1RC1LC_0RD1LA_0RE---_1LF1RA_1LG0LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RC_0LD1RA_0LE---_1RF1LA_1RG0RG_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1271_01 : ~halts (TM_from_str "1RB0RF_0LC---_1RA1LD_0LE1LG_1LC0LE_1LC1RF_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1LA1RD_0RE1RG_1RC0RE_1RC1LF_1RC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1271_02 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LE0LD_1LC1LG_1RA0RC_1LB1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LE_1RE0RD_1RC1RG_1LA0LC_1RB1LF_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1271_03 : ~halts (TM_from_str "1RB0RF_0LC0RE_1RA1LD_1RE1LC_1LG1RA_1RE1LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LE_1LA1RD_1LE1RC_1RG1LA_1LE1RB_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1271_04 : ~halts (TM_from_str "1RB0RF_0RC0LC_0LD1LE_1LB1RD_1RA0LA_0RD1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RC_0RD1RE_1RB1LD_1LA0RA_0LD1LG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1271_05 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD1LE_0LC0RF_1LC0LC_---1RA_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1LD1RE_0RC0LF_1RC0RC_---1LA_1LG0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1271_06 : ~halts (TM_from_str "1RB0RF_0RC1RC_1RD0RB_1RE1RA_1LA1LG_---1RG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LC_1LD0LB_1LE1LA_1RA1RG_---1LG_1RE0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1271_07 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD0LD_1RE0LG_0LA0LF_1LE0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB0RC_1LD0RD_1LE0RG_0RA0RF_1RE0LC_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1271_08 : ~halts (TM_from_str "1RB0RF_1LB1RC_0RF1LD_---0LE_1RF0LC_1LG1RC_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1LC_0LF1RD_---0RE_1LF0RC_1RG1LC_0RA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1271_09 : ~halts (TM_from_str "1RB0RF_1LC---_1RF1LD_1LE0LC_1RA0LD_0RG1RC_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LF1RD_1RE0RC_1LA0RD_0LG1LC_1LD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1271_10 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LD1RC_0LF0LE_0RD0LC_1RG---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1RD1LC_0RF0RE_0LD0RC_1LG---_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1271_11 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RD0LC_1RE0LG_0LF1RB_1LD1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LD0RC_1LE0RG_0RF1LB_1RD1RF_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1271_12 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RE0LD_1RA0LG_0LF0LG_1RA---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_0LE0RD_1LA0RG_0RF0RG_1LA---_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1271_13 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LG1LA_1LC0RE_1RA---_1RF0LD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1RG1RA_1RC0LE_1LA---_1LF0RD_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1271_14 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RE0LD_1LC0LD_1RB0RA_0RE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LE0RD_1RC0RD_1LB0LA_0LE1LG_0RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1271_15 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LC_1RB0RD_1LF0RG_1RA0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RC_1LB0LD_1RF0LG_1LA0RB_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1271_16 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1RA0LC_0RC0RG_1RA1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RD_1LA0RC_0LC0LG_1LA1LB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1271_17 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LG1LD_1LE0LB_1RA0LA_1LB1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RG1RD_1RE0RB_1LA0RA_1RB1LA_---1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1271_18 : ~halts (TM_from_str "1RB0RF_1LC0RF_---0LD_0LE0LG_0RE1LF_1RA0LB_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---0RD_0RE0RG_0LE1RF_1LA0RB_1RD1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1271_19 : ~halts (TM_from_str "1RB0RF_1LC0RF_---0LD_1LE1LB_1LF0LA_1RA0LG_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---0RD_1RE1RB_1RF0RA_1LA0RG_1RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1271_20 : ~halts (TM_from_str "1RB0RF_1LC0RF_---0LD_1LE1LG_1LF1LF_1RA0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---0RD_1RE1RG_1RF1RF_1LA0RG_1RF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1271_21 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD0LC_0LE0RA_1RE0LA_1RA1LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0RD0RC_0RE0LA_1LE0RA_1LA1RF_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1271_22 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RE1LD_0RD0LC_1RA0RG_1LF0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1LE1RD_0LD0RC_1LA0LG_1RF0LB_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1271_23 : ~halts (TM_from_str "1RB0RF_1LC1LC_1LD0LB_1RE0LC_1RA1RF_0LF1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_1RD0RB_1LE0RC_1LA1LF_0RF1LG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1271_24 : ~halts (TM_from_str "1RB0RF_1LC1LG_---0LD_1RE0LE_0RF1LC_1LG1RE_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_---0RD_1LE0RE_0LF1RC_1RG1LE_1LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
