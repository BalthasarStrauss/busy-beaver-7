(* CTL7D_3933.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3933) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3933_00 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LE1LD_1LA---_0RA0LF_1LG0LG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_0RE1RD_1RA---_0LA0RF_1RG0RG_0LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3933_01 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD0LC_1RD1LE_---0LA_1LF1RB_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD0RC_1LD1RE_---0RA_1RF1LB_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3933_02 : ~halts (TM_from_str "1RB1RF_1LC1LE_0RD0LB_1RF1RA_1LB1LB_1RG0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_0LD0RB_1LF1LA_1RB1RB_1LG0LD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3933_03 : ~halts (TM_from_str "1RB1RF_1LC1LG_---1LD_1LE0LD_1RF1LB_1RA1RG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RG_---1RD_1RE0RD_1LF1RB_1LA1LG_1LD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3933_04 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RG---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LG---_1RG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3933_05 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RD1LB_---0RA_0RB1RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1LD1RB_---0LA_0LB1LG_1LA1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3933_06 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RD0LB_0LG0RE_1RA0RC_0RC---_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1LD0RB_0RG0LE_1LA0LC_0LC---_0RC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3933_07 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0LF_0LF1LE_1LF1LD_1RG1LC_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD0RF_0RF1RE_1RF1RD_1LG1RC_0LA0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3933_08 : ~halts (TM_from_str "1RB1RF_1RC0LA_1RD0RC_1RE1RG_1LB0LE_1LE1RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RA_1LD0LC_1LE1LG_1RB0RE_1RE1LC_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3933_09 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LD0LE_0RA0LC_1LD0LF_0RG---_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LB_0RD0RE_0LA0RC_1RD0RF_0LG---_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3933_10 : ~halts (TM_from_str "1RB1RG_0LC0RA_---1RD_1RE1LE_1LF1LD_0RA0LE_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_---1LD_1LE1RE_1RF1RD_0LA0RE_0LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3933_11 : ~halts (TM_from_str "1RB1RG_0LC0RC_0RA1LD_0LE---_0LF1LC_1LB0LB_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LC_0LA1RD_0RE---_0RF1RC_1RB0RB_1RF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3933_12 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LE0RD_0RB0LD_1LD0LA_0LA1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_1RE0LD_0LB0RD_1RD0RA_0RA1LA_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3933_13 : ~halts (TM_from_str "1RB1RG_0LC1LB_0LD1LC_1RE1RA_1LF---_0RA1RF_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_0RD1RC_1LE1LA_1RF---_0LA1LF_1LC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3933_14 : ~halts (TM_from_str "1RB1RG_0LC1RA_1LD1LC_1RE0LD_0RB0RF_0LD0RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LA_1RD1RC_1LE0RD_0LB0LF_0RD0LD_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3933_15 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LD0LC_1LE0RC_0RF0LC_1RD1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LF_1RD0RC_1RE0LC_0LF0RC_1LD1LA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3933_16 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RA_1LE0LE_1RB0LD_1RB0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD1LA_1RE0RE_1LB0RD_1LB0RE_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3933_17 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD1RA_1LE0LE_1RB0LD_0LG0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD1LA_1RE0RE_1LB0RD_0RG0LC_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3933_18 : ~halts (TM_from_str "1RB1RG_1LB0RC_1LE0LD_1RE1LC_1RF0LC_1LC1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0LC_1RE0RD_1LE1RC_1LF0RC_1RC1LA_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3933_19 : ~halts (TM_from_str "1RB1RG_1LC0LA_1LA1RD_0RC1LE_---0LF_1RD0LD_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_1RA1LD_0LC1RE_---0RF_1LD0RD_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3933_20 : ~halts (TM_from_str "1RB1RG_1LC0LD_1LA1LB_1LB0RE_1RF0RF_1RD1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1RA1RB_1RB0LE_1LF0LF_1LD1LB_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3933_21 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RA1LD_0LE0RE_0LF0LB_0RG---_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1LA1RD_0RE0LE_0RF0RB_0LG---_1LC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3933_22 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RA0LD_1LA0LB_---1LF_1RC0RD_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LA0RD_1RA0RB_---1RF_1LC0LD_0LC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3933_23 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LA0LD_1LE---_1LF0LF_1LC1LE_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RA0RD_1RE---_1RF0RF_1RC1RE_0LF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3933_24 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LF0RD_1LG1LE_1LB---_0LD0LC_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RF0LD_1RG1RE_1RB---_0RD0RC_1LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
