(* CTL7D_6496.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6496) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6496_00 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RD_0LE0RG_1RF0LD_0LF1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LD_0RE0LG_1LF0RD_0RF1LA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6496_01 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LC0RB_1RB0LE_0LF1LB_0LG1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RA_1RC0LB_1LB0RE_0RF1RB_0RG1RB_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6496_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LA_0LC0LB_1RF---_0RG1LA_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0RA_0RC0RB_1LF---_0LG1RA_1LB1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6496_03 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_1RE0LB_1RB---_1LD0RG_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LF_1LE0RB_1LB---_1RD0LG_0LB1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6496_04 : ~halts (TM_from_str "1RB0LE_0LC---_1LA0RD_1RC1RA_0LF1LG_1RA1LF_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1RA0LD_1LC1LA_0RF1RG_1LA1RF_0LC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6496_05 : ~halts (TM_from_str "1RB0LE_0LC1LD_0RD1LC_0RE1LB_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RD_0LD1RC_0LE1RB_0LF1LE_1LG1LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6496_06 : ~halts (TM_from_str "1RB0LE_0LC1RE_0LD1LC_0RA1LC_0RF1RE_1RG1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_0RD1RC_0LA1RC_0LF1LE_1LG1LA_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6496_07 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LE0RD_1LB0RC_1RD0LF_1LA0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1RE0LD_1RB0LC_1LD0RF_1RA0RF_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6496_08 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD---_1LE0RD_1RF1LA_1RG1RB_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RA_0RD---_1RE0LD_1LF1RA_1LG1LB_1LF1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6496_09 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD1RF_1RE0LA_1LA0LD_0RG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_0RD1LF_1LE0RA_1RA0RD_0LG---_0RG1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6496_10 : ~halts (TM_from_str "1RB0LE_1LC1LE_---0LD_1LA0RF_1LG1RF_0LA0RD_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RE_---0RD_1RA0LF_1RG1LF_0RA0LD_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6496_11 : ~halts (TM_from_str "1RB0LE_1RC0LC_1RD0RC_0LE0RE_0LA0RF_1RG---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RC_1LD0LC_0RE0LE_0RA0LF_1LG---_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6496_12 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RG_1RB0LE_1LF1LE_1RG1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RB_0RD0LG_1LB0RE_1RF1RE_1LG1RA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6496_13 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD0RG_1LE1RE_0LA0RF_1LE0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD0LG_1RE1LE_0RA0LF_1RE0RA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6496_14 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RF0RD_---1RE_0LB1RB_0LG1RG_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LF0LD_---1LE_0RB1LB_0RG1LG_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6496_15 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB0LE_0RF1LE_---0RA_1LG0RC_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1RB0RE_0LF1RE_---0LA_1RG0LC_1RB0RG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6496_16 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD0RE_0LE0LA_1LF0RC_1RC0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB0LC_1RD0LE_0RE0RA_1RF0LC_1LC0RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6496_17 : ~halts (TM_from_str "1RB0LG_0LC0LA_1LE0RD_1LB0RC_1RF0LE_1LB0RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RA_1RE0LD_1RB0LC_1LF0RE_1RB0LC_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6496_18 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE1RD_0RE0LB_1RF1LA_1LA0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RE1LD_0LE0RB_1LF1RA_1RA0RE_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6496_19 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD---_0RE0LF_1RF0RC_1LA0LA_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RE_1LD---_0LE0RF_1LF0LC_1RA0RA_1RD1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6496_20 : ~halts (TM_from_str "1RB0RA_0LC1RG_1RA0LD_0RE0LF_0LF0RD_1LC1RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LG_1LA0RD_0LE0RF_0RF0LD_1RC1LD_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6496_21 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1LE_1RA0LC_0RF1LF_1LE0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_1RD1RE_1LA0RC_0LF1RF_1RE0RG_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6496_22 : ~halts (TM_from_str "1RB0RB_0LC0LE_1RD1LD_0RE0LG_1LG0RF_1RA---_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RE_1LD1RD_0LE0RG_1RG0LF_1LA---_1RA0LD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6496_23 : ~halts (TM_from_str "1RB0RB_1LC0LE_1RB1RD_0RE1LA_1LF0RG_1LC0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RE_1LB1LD_0LE1RA_1RF0LG_1RC0RF_1LC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6496_24 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RE0LD_1LC0LA_1LC0LF_1RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RE_1LE0RD_1RC0RA_1RC0RF_1LA0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
