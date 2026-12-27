(* CTL7D_5708.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5708) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5708_00 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LC1RA_0RB---_1LF0RG_1LE1LB_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0RC1LA_0LB---_1RF0LG_1RE1RB_0LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5708_01 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LC1RA_1LD0RB_0RF0RG_0RG---_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0RC1LA_1RD0LB_0LF0LG_0LG---_0LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5708_02 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LC1RA_1RE---_1LF0RG_1LE0RB_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0RC1LA_1LE---_1RF0LG_1RE0LB_1LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5708_03 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LC1RA_1RE1LG_1LF0RD_1LE0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0RC1LA_1LE1RG_1RF0LD_1RE0LB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5708_04 : ~halts (TM_from_str "1RB1RD_1LC1LE_---0RA_1LB1RB_1RF1RC_1LG1LF_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_---0LA_1RB1LB_1LF1LC_1RG1RF_0LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5708_05 : ~halts (TM_from_str "1RB1RD_1RC---_0RD1RF_1LE0LA_0LF0LF_0RB0RG_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0LD1LF_1RE0RA_0RF0RF_0LB0LG_0RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5708_06 : ~halts (TM_from_str "1RB1RD_1RC1LF_0RD---_1LE0RE_0LB0RC_0LG0LC_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RF_0LD---_1RE0LE_0RB0LC_0RG0RC_1RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5708_07 : ~halts (TM_from_str "1RB1RE_0RC1LB_1RD0LB_1LA1RC_---0RF_1LG1RA_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RB_1LD0RB_1RA1LC_---0LF_1RG1LA_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5708_08 : ~halts (TM_from_str "1RB1RE_0RC1LC_1LD0RA_1LB1LF_0LC1RE_---1LG_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RC_1RD0LA_1RB1RF_0RC1LE_---1RG_1LE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5708_09 : ~halts (TM_from_str "1RB1RE_1LC---_1LD0LC_1RA1LD_1RF0LG_0RB0RD_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RD0RC_1LA1RD_1LF0RG_0LB0LD_0LE1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5708_10 : ~halts (TM_from_str "1RB1RE_1LC0LA_0RE0LD_0LB1LG_0RA0RF_1LA---_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0LE0RD_0RB1RG_0LA0LF_1RA---_0RC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5708_11 : ~halts (TM_from_str "1RB1RE_1LC0LE_1LD1LC_1RA0LF_1RD0RD_0LG---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RE_1RD1RC_1LA0RF_1LD0LD_0RG---_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5708_12 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RD0LC_1LE0RA_0LB---_0LG0RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LD0RC_1RE0LA_0RB---_0RG0LG_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5708_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RG0LD_0LE0LC_0RF1LD_0RB---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1LG0RD_0RE0RC_0LF1RD_0LB---_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5708_14 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RF1LD_1LE1LF_0RA0LD_0LB0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LF1RD_1RE1RF_0LA0RD_0RB0LB_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5708_15 : ~halts (TM_from_str "1RB1RE_1LC1LF_0RA0LD_1LB1LC_1LD1RA_0LB0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_0LA0RD_1RB1RC_1RD1LA_0RB0RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5708_16 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RB0LD_0LB0LC_1LA0RF_0RE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0LB0RD_0RB0RC_1RA0LF_0LE0LG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5708_17 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LA0LC_0RB1RE_1LF0LF_0RG0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RA0RC_0LB1LE_1RF0RF_0LG0RE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5708_18 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LA1LD_1LE0LG_1RA0LF_0RA1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1RA1RD_1RE0RG_1LA0RF_0LA1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5708_19 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RD1LB_0LD0RA_---0RF_1LD0RD_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1LD1RB_0RD0LA_---0LF_1RD0LD_1LB0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5708_20 : ~halts (TM_from_str "1RB1RE_1RC0RD_1RD1LF_1LE1RA_0RC0LE_0RG0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LD_1LD1RF_1RE1LA_0LC0RE_0LG0RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5708_21 : ~halts (TM_from_str "1RB1RF_0LC1RA_0LE1LD_1LC0RC_0RA1LG_1RD0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LA_0RE1RD_1RC0LC_0LA1RG_1LD0LD_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5708_22 : ~halts (TM_from_str "1RB1RF_1LC---_---1LD_0RE1LF_1LG0RD_1RE0LG_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_---1RD_0LE1RF_1RG0LD_1LE0RG_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5708_23 : ~halts (TM_from_str "1RB1RF_1LC0LC_0LD1LB_0RD1RE_0RA1RE_1RG0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_0RD1RB_0LD1LE_0LA1LE_1LG0RE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5708_24 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RE0LD_0LB0RC_0RA1RE_1RG---_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_1LE0RD_0RB0LC_0LA1LE_1LG---_0RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
