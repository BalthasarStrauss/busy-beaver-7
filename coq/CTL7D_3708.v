(* CTL7D_3708.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3708) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3708_00 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB0RF_0LE0LC_1LB---_0RG0RG_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_0RB0LF_0RE0RC_1RB---_0LG0LG_0RA1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3708_01 : ~halts (TM_from_str "1RB0RE_1RC1RD_0LD0LC_1RG0RE_1LF1RA_1LC0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LD_0RD0RC_1LG0LE_1RF1LA_1RC0LA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3708_02 : ~halts (TM_from_str "1RB0RF_0LC0RE_1RE1LD_0LB1LG_0RA0RC_1LG0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LE_1LE1RD_0RB1RG_0LA0LC_1RG0RB_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3708_03 : ~halts (TM_from_str "1RB0RF_0LC0RF_1LF1LD_1LE0RA_1LB1LC_1RD1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LF_1RF1RD_1RE0LA_1RB1RC_1LD1RG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3708_04 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LD1LC_1LE0LF_1RA0LE_1RE0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LG_1RD1RC_1RE0RF_1LA0RE_1LE0RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3708_05 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LE1RD_1LE---_1RA0LB_0RA1RD_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LG_1RE1LD_1RE---_1LA0RB_0LA1LD_0LE1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3708_06 : ~halts (TM_from_str "1RB0RF_0LC1RD_1LD1LB_1RE1LG_---1LF_0RD1RA_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LD_1RD1RB_1LE1RG_---1RF_0LD1LA_1RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3708_07 : ~halts (TM_from_str "1RB0RF_0RC0LB_1RD0LF_0RE---_1RF1RG_1LA1LF_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RB_1LD0RF_0LE---_1LF1LG_1RA1RF_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3708_08 : ~halts (TM_from_str "1RB0RF_1LC---_0LD0LC_0LE1RG_1RE0RF_0RG1RA_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RD0RC_0RE1LG_1LE0LF_0LG1LA_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3708_09 : ~halts (TM_from_str "1RB0RF_1LC---_1LF0LD_1RE0LC_1LD0RA_1LG1LF_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RF0RD_1LE0RC_1RD0LA_1RG1RF_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3708_10 : ~halts (TM_from_str "1RB0RF_1LC---_1LG1RD_1LE0LD_0RA0RG_0RC1RA_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RG1LD_1RE0RD_0LA0LG_0LC1LA_1RD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3708_11 : ~halts (TM_from_str "1RB0RF_1LC0LD_0RD0LB_0RA1LE_1LD---_1RA1RG_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_0LD0RB_0LA1RE_1RD---_1LA1LG_0LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3708_12 : ~halts (TM_from_str "1RB0RF_1LC0LF_0RA0LD_0LE1LD_0LB0LC_1RC0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_0LA0RD_0RE1RD_0RB0RC_1LC0LG_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3708_13 : ~halts (TM_from_str "1RB0RF_1LC0LF_0RD1LB_---1LE_1LA1LG_0LE1RG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_0LD1RB_---1RE_1RA1RG_0RE1LG_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3708_14 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LF0LD_1LE0LG_1LB0LC_1RA0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RF0RD_1RE0RG_1RB0RC_1LA0RD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3708_15 : ~halts (TM_from_str "1RB0RF_1LC0RB_1LE1LD_0LC0LG_0RF1LC_0LD1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1RE1RD_0RC0RG_0LF1RC_0RD1LA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3708_16 : ~halts (TM_from_str "1RB0RF_1LC0RB_1RD0LC_0LE0RA_1RC1LC_1RE0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1LD0RC_0RE0LA_1LC1RC_1LE0LG_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3708_17 : ~halts (TM_from_str "1RB0RF_1LC0RC_1LD1LB_1LE1LG_1RF1RA_1LB1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1RD1RB_1RE1RG_1LF1LA_1RB1LE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3708_18 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LD0LC_1LE0RG_1RA0LC_0RE1LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_0RD0RC_1RE0LG_1LA0RC_0LE1RF_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3708_19 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RA1LD_0RE1LB_---0RF_1RG0LB_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LA1RD_0LE1RB_---0LF_1LG0RB_1LA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3708_20 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1RA1LC_1LB0RG_---1RA_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RD_1LA1RC_1RB0LG_---1LA_0LD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3708_21 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LF0LD_1RA0LG_0RC0LG_0RE---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RF0RD_1LA0RG_0LC0RG_0LE---_1LD0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3708_22 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LE0LD_1LC1LB_1LF0LG_1RA0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_0RE0RD_1RC1RB_1RF0RG_1LA0LA_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3708_23 : ~halts (TM_from_str "1RB0RF_1LC0RG_---0LD_1RE1LD_0RF1LG_1RA0LF_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_---0RD_1LE1RD_0LF1RG_1LA0RF_0LC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3708_24 : ~halts (TM_from_str "1RB0RF_1LC1LG_---0LD_1LE0LB_1LF1LE_1RG1LA_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_---0RD_1RE0RB_1RF1RE_1LG1RA_1RD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
