(* CTL7D_4121.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4121) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4121_00 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LG_0LC1LC_0RA1RF_1LD0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0RG_0RC1RC_0LA1LF_1RD0LC_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4121_01 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0RG_0LF1LB_1LE0LD_0RG0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD0LG_0RF1RB_1RE0RD_0LG0RA_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4121_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA---_0LE1LE_1LA1RB_0RA1RG_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA---_0RE1RE_1RA1LB_0LA1LG_1RD0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4121_03 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD0LF_1LE0RA_1LF1LE_1LA0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_0LD0RF_1RE0LA_1RF1RE_1RA0RE_---0LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4121_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RF_0LF1LE_0LA0LC_0RA0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LF_0RF1RE_0RA0RC_0LA0RD_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4121_05 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RB_---0LE_1RF1LE_0LA1LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LB_---0RE_1LF1RE_0RA1RG_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4121_06 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RF_1RB1LE_0LD1LE_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LF_1LB1RE_0RD1RE_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4121_07 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0LG_1LC0RD_1LC0LF_1RB0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0RG_1RC0LD_1RC0RF_1LB0RB_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4121_08 : ~halts (TM_from_str "1RB0LD_1RC1RA_1RD0RF_1LE1LA_1RA1LE_0RG---_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1LD0LF_1RE1RA_1LA1RE_0LG---_0LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4121_09 : ~halts (TM_from_str "1RB0LD_1RC1RB_0RD0RC_0LE0RE_1LF0RA_1RF1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_0LD0LC_0RE0LE_1RF0LA_1LF1RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4121_10 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_0RE0LA_1LA0LA_0RE0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LF_0LE0RA_1RA0RA_0LE0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4121_11 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0RB_0RA1RE_0LF---_0LG0LF_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_1RA0LB_0LA1LE_0RF---_0RG0RF_1LD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4121_12 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD0RB_1LB1LD_1RA0LF_1LG0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD0LB_1RB1RD_1LA0RF_1RG0RE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4121_13 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LG_0LF1LE_0RF0LA_1RA0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RG_0RF1RE_0LF0RA_1LA0RC_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4121_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_1LC0LE_1LA1RG_0RE1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LA_1RC0RE_1RA1LG_0LE1LB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4121_15 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0RF_1LE1LD_0LA0RA_1LB1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0LF_1RE1RD_0RA0LA_1RB1LB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4121_16 : ~halts (TM_from_str "1RB0LD_1RC1RG_1RD0RF_1LE0LE_1RD0LA_1RA0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1LD0LF_1RE0RE_1LD0RA_1LA0LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4121_17 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LE0RF_1RA0LA_1RG1RA_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD---_1RE0LF_1LA0RA_1LG1LA_1LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4121_18 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LE0RG_0RF0LA_0LG0RB_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD---_1RE0LG_0LF0RA_0RG0LB_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4121_19 : ~halts (TM_from_str "1RB0LE_0LC0LB_1RC0RD_1LE1RD_1LB1LF_1LG1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RB_1LC0LD_1RE1LD_1RB1RF_1RG1RA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4121_20 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LG1RD_1LA1RF_0LD0LA_1RC---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_1RG1LD_1RA1LF_0RD0RA_1LC---_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4121_21 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RA1LD_1LE0LG_0LC1LE_---1RC_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_0LA1RD_1RE0RG_0RC1RE_---1LC_1LG1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4121_22 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1LD_1LC1RE_1LG1LA_1RB1RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_1LA1RD_1RC1LE_1RG1RA_1LB1LD_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4121_23 : ~halts (TM_from_str "1RB0LE_0LC1LD_1RF1LA_1LG0RA_1LC---_0RD0RC_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RD_1LF1RA_1RG0LA_1RC---_0LD0LC_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4121_24 : ~halts (TM_from_str "1RB0LE_0LC1LG_---1RD_1LA1RF_1RF0LF_0RD0LC_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RG_---1LD_1RA1LF_1LF0RF_0LD0RC_1LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
