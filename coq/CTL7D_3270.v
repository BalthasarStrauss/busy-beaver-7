(* CTL7D_3270.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3270) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3270_00 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LB0LC_0LG0RF_---0RC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RB0RC_0RG0LF_---0LC_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3270_01 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_0LE1LD_1RF0LE_1RA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_0RE1RD_1LF0RE_1LA1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3270_02 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1LE0RB_1RA0LB_0RE1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD0RC_1RE0LB_1LA0RB_0LE1LG_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3270_03 : ~halts (TM_from_str "1RB0RE_1RC---_0RD1LA_1LE1RB_0LF0RF_0LA0LG_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0LD1RA_1RE1LB_0RF0LF_0RA0RG_0LE0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3270_04 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RG_0LE1LD_0RF0LD_0LA1RE_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD0LG_0RE1RD_0LF0RD_0RA1LE_0LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3270_05 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD0RD_1RF0LA_1LA---_0RG1LD_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD0LD_1LF0RA_1RA---_0LG1RD_1LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3270_06 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD1LE_0LA1LB_0LF1RA_1LG1LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RC_1RD1RE_0RA1RB_0RF1LA_1RG1RC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3270_07 : ~halts (TM_from_str "1RB0RE_1RC1LC_1LD0LE_1RF0LC_0LD0RG_0RA1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RC_1RD0RE_1LF0RC_0RD0LG_0LA1LA_1LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3270_08 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB1RD_1RF1LE_1LD0LB_---1RG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_0RB1LD_1LF1RE_1RD0RB_---1LG_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3270_09 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0LF_0LE1LA_0RA0LC_1RB0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RD0RF_0RE1RA_0LA0RC_1LB0RG_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3270_10 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LD1LF_0LA0RA_1LF---_0LC0RB_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LG_1RD1RF_0RA0LA_1RF---_0RC0LB_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3270_11 : ~halts (TM_from_str "1RB0RF_0LC---_1RD0RC_0LE0RA_1LF1LE_0RG0LD_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1LD0LC_0RE0LA_1RF1RE_0LG0RD_1RB1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3270_12 : ~halts (TM_from_str "1RB0RF_0LC0RD_---0RD_1LE0LA_0LF1LE_1RG0LG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LD_---0LD_1RE0RA_0RF1RE_1LG0RG_1LD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3270_13 : ~halts (TM_from_str "1RB0RF_0LC0RF_1RE1LD_1LC0LB_---0RA_0RG0RC_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LF_1LE1RD_1RC0RB_---0LA_0LG0LC_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3270_14 : ~halts (TM_from_str "1RB0RF_0LC1RC_0RG1RD_1LE---_1LF0LF_1RA0LE_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_0LG1LD_1RE---_1RF0RF_1LA0RE_0RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3270_15 : ~halts (TM_from_str "1RB0RF_0LC1RC_0RG1RD_1LE---_1LF0LF_1RA0LE_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_0LG1LD_1RE---_1RF0RF_1LA0RE_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3270_16 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0LD_1LE0LC_1RA1LB_1RG0RD_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD0RD_1RE0RC_1LA1RB_1LG0LD_1RD1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3270_17 : ~halts (TM_from_str "1RB0RF_0RC0LC_0LD1RA_1LE0RE_0LA1LD_0RG1RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RC_0RD1LA_1RE0LE_0RA1RD_0LG1LC_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3270_18 : ~halts (TM_from_str "1RB0RF_0RC1RF_1LD1RD_1LE0RG_1LF0LD_1RA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LF_1RD1LD_1RE0LG_1RF0RD_1LA0RE_1LF---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3270_19 : ~halts (TM_from_str "1RB0RF_1LB0LC_0LD1RD_1RE0LG_1LA1LE_1LC1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB0RC_0RD1LD_1LE0RG_1RA1RE_1RC1LA_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3270_20 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RD0LB_1LB1LE_1RA0RG_1RE0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0LD0RB_1RB1RE_1LA0LG_1LE0RF_0LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3270_21 : ~halts (TM_from_str "1RB0RF_1LC0LD_1LF0LD_0LE0LB_0RC1LD_1RA0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1RF0RD_0RE0RB_0LC1RD_1LA0LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3270_22 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LD1RC_1LE0LD_0RF0LG_0RA1RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1RD1LC_1RE0RD_0LF0RG_0LA1LF_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3270_23 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RG1LD_1LE0LD_1LA---_0LG0RC_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LG1RD_1RE0RD_1RA---_0RG0LC_0LB1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3270_24 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1RE0LB_0LF0RD_0LC0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1LE0RB_0RF0LD_0RC0LG_1LC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
