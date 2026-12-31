(* CTL7D_7043.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7043) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7043_00 : ~halts (TM_from_str "1RB0RB_0RC0RE_1LD1LG_0RE---_0RG0LF_1LE0LB_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_1RD1RG_0LE---_0LG0RF_1RE0RB_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7043_01 : ~halts (TM_from_str "1RB0RB_1RC0LG_1RD0LA_0RE0LA_0LF0RF_1LB1LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RG_1LD0RA_0LE0RA_0RF0LF_1RB1RA_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7043_02 : ~halts (TM_from_str "1RB0RB_1RC0RG_1LD1LE_0LE0LC_1RF0RD_1RA1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LG_1RD1RE_0RE0RC_1LF0LD_1LA1LE_0RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7043_03 : ~halts (TM_from_str "1RB0RC_1LA0RE_1LD1LC_0RE1LA_0RF1RF_1RA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LE_1RD1RC_0LE1RA_0LF1LF_1LA0RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7043_04 : ~halts (TM_from_str "1RB0RD_1LC1LG_1LD0LC_0LE0RF_1RF---_0RA0LB_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_1RD0RC_0RE0LF_1LF---_0LA0RB_1LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7043_05 : ~halts (TM_from_str "1RB0RD_1RC---_0LA1LF_1LE1RE_0LC0RG_0RE0RA_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_0RA1RF_1RE1LE_0RC0LG_0LE0LA_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7043_06 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA0LE_0LC0LE_1LD1RG_1RE---_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA0RE_0RC0RE_1RD1LG_1LE---_0LB1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7043_07 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA0LE_0LC0LE_1LD1RG_1RE---_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA0RE_0RC0RE_1RD1LG_1LE---_0LB1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7043_08 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RB0LD_1LC1RD_1LF1RE_---0LG_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LB0RD_1RC1LD_1RF1LE_---0RG_1LG1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7043_09 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1RA_---1LB_0RF0LE_1RG0RD_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD1LA_---1RB_0LF0RE_1LG0LD_1RB0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7043_10 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD0RB_1LE0LC_0RF0LG_1LB1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RD0LB_1RE0RC_0LF0RG_1RB1LA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7043_11 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD0LA_1RF1LB_0RA1LC_0LC0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LE_1RD0RA_1LF1RB_0LA1RC_0RC0LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7043_12 : ~halts (TM_from_str "1RB0RG_0LC1LA_---1LD_1LE1LD_1RF0LB_1LG1RF_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RA_---1RD_1RE1RD_1LF0RB_1RG1LF_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7043_13 : ~halts (TM_from_str "1RB0RG_0LC1RE_0LD1LC_0RA0RB_1RF0RD_1RB0LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_0RD1RC_0LA0LB_1LF0LD_1LB0RE_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7043_14 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LB_1RB0LC_1RG0RF_1RB---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RB_1LB0RC_1LG0LF_1LB---_1LA0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7043_15 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD0LB_1LA0LB_0RF1LC_1RD0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_0RD0RB_1RA0RB_0LF1RC_1LD0LA_---0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7043_16 : ~halts (TM_from_str "1RB1LA_0LA0LC_0RD1RC_0RE0LB_1LE1LF_1RC0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0RC_0LD1LC_0LE0RB_1RE1RF_1LC0RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7043_17 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD1RF_1LE1LB_1LB1LD_1RB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RD1LF_1RE1RB_1RB1RD_1LB1LF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7043_18 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD0LA_1RE0LB_0LF---_1RA1LC_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD0RA_1LE0RB_0RF---_1LA1RC_0RF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7043_19 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD1RE_1RF0LA_0LE0RD_---1RG_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD1LE_1LF0RA_0RE0LD_---1LG_1LA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7043_20 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0LE_1RE1LA_0RF0LA_0RF1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RD_0RA0RE_1LE1RA_0LF0RA_0LF1LG_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7043_21 : ~halts (TM_from_str "1RB1LC_0RC1LE_0LD0RD_1LA1LF_0LF0RE_1RG---_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RE_0RD0LD_1RA1RF_0RF0LE_1LG---_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7043_22 : ~halts (TM_from_str "1RB1LC_0RC1RG_0LD---_1LE0RD_0LF1RD_0RF1LA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_0RD---_1RE0LD_0RF1LD_0LF1RA_0RE1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7043_23 : ~halts (TM_from_str "1RB1LC_1RC0RG_1RD0LC_1LE0LA_---0LF_1LA0LE_0RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1LD0RC_1RE0RA_---0RF_1RA0RE_0LG1LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7043_24 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LC1LA_0LE0LA_1RF0RA_0RG1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LC_1RC1RA_0RE0RA_1LF0LA_0LG1LF_---0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
