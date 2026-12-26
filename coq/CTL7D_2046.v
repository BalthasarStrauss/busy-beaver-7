(* CTL7D_2046.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2046) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2046_00 : ~halts (TM_from_str "1RB0LA_1LC1RA_1LD0LC_1RE0LD_0RA1RF_0RC0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_1RD0RC_1LE0RD_0LA1LF_0LC0LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2046_01 : ~halts (TM_from_str "1RB0LA_1RC---_0LD1RD_1RE1LD_1LA0RF_1LF1RG_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0RD1LD_1LE1RD_1RA0LF_1RF1LG_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2046_02 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0LA_1RE1LF_1LF0RG_1LC1RF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD0RA_1LE1RF_1RF0LG_1RC1LF_1LC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2046_03 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0LE_1RE1LF_1RF0RG_1LA0LA_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD0RE_1LE1RF_1LF0LG_1RA0RA_0LC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2046_04 : ~halts (TM_from_str "1RB0LA_1RC0LB_0RD0RG_1LE0RE_1LA1RF_0LB0RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RB_0LD0LG_1RE0LE_1RA1LF_0RB0LF_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2046_05 : ~halts (TM_from_str "1RB0LA_1RC0LC_1RD0LB_0RE---_0RF0RA_1LF0RG_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RC_1LD0RB_0LE---_0LF0LA_1RF0LG_0RE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2046_06 : ~halts (TM_from_str "1RB0LA_1RC0LE_1RD1LA_1LB1RF_0LG1LA_0RF0RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RE_1LD1RA_1RB1LF_0RG1RA_0LF0LC_0RE---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2046_07 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RD_1RG0LE_0RF1LE_1LA0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LD_1LG0RE_0LF1RE_1RA0RB_---0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2046_08 : ~halts (TM_from_str "1RB0LA_1RC0RD_0LB0LD_1LE0RA_1LF---_1LG1LC_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_0RB0RD_1RE0LA_1RF---_1RG1RC_1RA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2046_09 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD1LD_0LE1RF_1RA1LE_1LB1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD1RD_0RE1LF_1LA1RE_1RB1LF_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2046_10 : ~halts (TM_from_str "1RB0LB_0LC0LD_0RE1LD_1LC1LG_0RF1RE_1RA---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RD_0LE1RD_1RC1RG_0LF1LE_1LA---_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2046_11 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RD1LD_0LB0LA_1RF---_0LG0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_1LD1RD_0RB0RA_1LF---_0RG0LG_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2046_12 : ~halts (TM_from_str "1RB0LB_0LC0RG_0LE1LD_1LB1LF_1RF1LB_0RA---_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_0RE1RD_1RB1RF_1LF1RB_0LA---_0RD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2046_13 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LD1LB_1RE---_0RG1LF_0RA1LE_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1RD1RB_1LE---_0LG1RF_0LA1RE_0LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2046_14 : ~halts (TM_from_str "1RB0LB_0LC1LF_---0LD_1RE1LF_1LD1RG_1LA1LE_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RF_---0RD_1LE1RF_1RD1LG_1RA1RE_1RF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2046_15 : ~halts (TM_from_str "1RB0LB_0LC1LG_1RF0RD_0RE1LE_1RC1RG_1LD---_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RG_1LF0LD_0LE1RE_1LC1LG_1RD---_0LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2046_16 : ~halts (TM_from_str "1RB0LB_0LC1RF_0RE1LD_0LE0RE_1RA1LG_1LB0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LF_0LE1RD_0RE0LE_1LA1RG_1RB0LF_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2046_17 : ~halts (TM_from_str "1RB0LB_0RC0LF_1RD---_1RE0RG_1LA1LD_0RE0LA_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RF_1LD---_1LE0LG_1RA1RD_0LE0RA_0RC1LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2046_18 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LA---_1LE1RE_1RG1RF_1LA0LF_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RD_1RA---_1RE1LE_1LG1LF_1RA0RF_0LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2046_19 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD0LC_1LA---_1RF0LE_1RG0RB_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RE_1RD0RC_1RA---_1LF0RE_1LG0LB_1RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2046_20 : ~halts (TM_from_str "1RB0LB_0RC1RC_0RD0RG_1LE1RA_1LF1LD_0RD0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LC_0LD0LG_1RE1LA_1RF1RD_0LD0RE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2046_21 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LB1LD_0RE0RA_0RC0RF_1RG---_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RB1RD_0LE0LA_0LC0LF_1LG---_1LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2046_22 : ~halts (TM_from_str "1RB0LB_1LB0RC_1LE0LD_1LC1LG_1RF1RA_---0RE_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RB0LC_1RE0RD_1RC1RG_1LF1LA_---0LE_0RD1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2046_23 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RD1RC_1LA0RE_1RF0RG_1LC1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_1LD1LC_1RA0LE_1LF0LG_1RC1LD_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2046_24 : ~halts (TM_from_str "1RB0LB_1LC0LE_1RD0LB_1RA0RC_1LG1LF_0RG0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RE_1LD0RB_1LA0LC_1RG1RF_0LG0RA_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
