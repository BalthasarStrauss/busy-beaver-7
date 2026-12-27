(* CTL7D_5257.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5257) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5257_00 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD1RA_0RF0LE_1LF0LG_0LA0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD1LA_0LF0RE_1RF0RG_0RA0RF_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5257_01 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD1RD_1RG0LE_1LF0LA_0LA0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD1LD_1LG0RE_1RF0RA_0RA0RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5257_02 : ~halts (TM_from_str "1RB1RC_1LC0RA_1LE1LD_1LB0LB_0RF0LB_---1RG_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1RE1RD_1RB0RB_0LF0RB_---1LG_0LD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5257_03 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RA0LD_1LA1LE_1RF1LG_---0LA_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LA0RD_1RA1RE_1LF1RG_---0RA_0RF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5257_04 : ~halts (TM_from_str "1RB1RC_1LC1RC_1RD0LD_0RE1LF_1LB0RA_0LG0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LC_1LD0RD_0LE1RF_1RB0LA_0RG0RC_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5257_05 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD1RF_0LB1LE_1RA0LD_0RG1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD1LF_0RB1RE_1LA0RD_0LG1LE_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5257_06 : ~halts (TM_from_str "1RB1RC_1RC0RE_1RD0RA_0LE0LD_1RF1LE_1RG0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LE_1LD0LA_0RE0RD_1LF1RE_1LG0RD_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5257_07 : ~halts (TM_from_str "1RB1RD_0LC0RA_1LB1RC_1LE1RA_---0LF_1LG1LE_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_1RB1LC_1RE1LA_---0RF_1RG1RE_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5257_08 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD0RF_1LE1LD_---1LF_0LA0LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LF_1RD0LF_1RE1RD_---1RF_0RA0RG_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5257_09 : ~halts (TM_from_str "1RB1RD_0RC0RG_1LD1LF_1LE0LD_1LF1LC_1RB0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1RD1RF_1RE0RD_1RF1RC_1LB0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5257_10 : ~halts (TM_from_str "1RB1RD_1LB1RC_---0RD_1LE1RA_0LF0LF_1LF1LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1LC_---0LD_1RE1LA_0RF0RF_1RF1RG_1RA0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5257_11 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RE0LD_1RE0LG_0RF---_1RA0LC_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LE0RD_1LE0RG_0LF---_1LA0RC_1RF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5257_12 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LD_0RE1RF_1LB0LE_0RC1RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0LA1RD_0LE1LF_1RB0RE_0LC1LG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5257_13 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LB_1RE0LF_0RA1RF_0RG1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RB_1LE0RF_0LA1LF_0LG1LE_---1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5257_14 : ~halts (TM_from_str "1RB1RD_1LC1RE_1LA0LD_1LE0RB_0RA0RF_1RG0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1RA0RD_1RE0LB_0LA0LF_1LG0RG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5257_15 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RA_1RF1LE_1LC0LC_1RB0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0LA_1LF1RE_1RC0RC_1LB0LD_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5257_16 : ~halts (TM_from_str "1RB1RE_1LC0LB_0RA0LD_1LB0RD_0RF0RC_0LC1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_0LA0RD_1RB0LD_0LF0LC_0RC1LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5257_17 : ~halts (TM_from_str "1RB1RE_1LC0LG_0RA0LD_1LB1LF_0RD1RF_0RC---_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_0LA0RD_1RB1RF_0LD1LF_0LC---_0LE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5257_18 : ~halts (TM_from_str "1RB1RE_1LC0RA_---0LD_0LE0LA_0RF1LB_1RG1RA_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_---0RD_0RE0RA_0LF1RB_1LG1LA_1LB1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5257_19 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LF0LD_1RE0LG_1LF1RE_1RG0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RF0RD_1LE0RG_1RF1LE_1LG0RB_1RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5257_20 : ~halts (TM_from_str "1RB1RE_1LC0RB_0RE0LD_0LC---_1LF1LG_1LA0LB_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_0LE0RD_0RC---_1RF1RG_1RA0RB_0LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5257_21 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LG_0RG1RF_0RC---_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RG_0LG1LF_0LC---_1RB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5257_22 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LE_0RG1RF_0RC---_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RE_0LG1LF_0LC---_1RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5257_23 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LG_0RD1RF_0RC---_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RG_0LD1LF_0LC---_0LG0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5257_24 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LG_0RD1RF_0RC0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RG_0LD1LF_0LC0RD_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
