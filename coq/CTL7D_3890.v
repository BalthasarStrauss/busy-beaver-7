(* CTL7D_3890.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3890) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3890_00 : ~halts (TM_from_str "1RB1RD_0LC0RA_0RD0RD_1LE0LB_0LF0LD_1LA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_0LD0LD_1RE0RB_0RF0RD_1RA0RG_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3890_01 : ~halts (TM_from_str "1RB1RD_0LC0RF_0LD1LC_1RE1LB_0RA---_0LD0RG_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LF_0RD1RC_1LE1RB_0LA---_0RD0LG_1RG0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3890_02 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RD1LC_---1RE_1RA0LF_1LA1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LG_1LD1RC_---1LE_1LA0RF_1RA1RF_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3890_03 : ~halts (TM_from_str "1RB1RD_0LC1LD_1LE0RD_1LB0RA_1LF1LB_1LG0RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RD_1RE0LD_1RB0LA_1RF1RB_1RG0LF_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3890_04 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LA1RA_1RG0LE_1RF1LE_0LF0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RD_1RA1LA_1LG0RE_1LF1RE_0RF0RC_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3890_05 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD0LC_1LE0RF_1RA1LC_1RG0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RF_1RD0RC_1RE0LF_1LA1RC_1LG0RF_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3890_06 : ~halts (TM_from_str "1RB1RD_1LC---_0LE1LD_1RE1LF_1LG0RD_0RA0LB_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RE1RD_1LE1RF_1RG0LD_0LA0RB_1RD0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3890_07 : ~halts (TM_from_str "1RB1RD_1LC0LC_1LD1LB_1RE1LF_1RG0RA_0LE1RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1RD1RB_1LE1RF_1LG0LA_0RE1LE_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3890_08 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RD1LB_1RA0RE_---1RF_1RG0RG_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LD1RB_1LA0LE_---1LF_1LG0LG_0LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3890_09 : ~halts (TM_from_str "1RB1RD_1LC0RD_---0RA_1LE0LB_1RC0RF_0LD0LG_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_---0LA_1RE0RB_1LC0LF_0RD0RG_1RF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3890_10 : ~halts (TM_from_str "1RB1RD_1LC0RD_0LF1LD_0RB0LE_1RD---_0LG1LF_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_0RF1RD_0LB0RE_1LD---_0RG1RF_1LG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3890_11 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RA0LB_1LB0RE_0RG0LF_0RC---_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1LA0RB_1RB0LE_0LG0RF_0LC---_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3890_12 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RA0LB_1LB0RE_1RF1RA_---1LG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1LA0RB_1RB0LE_1LF1LA_---1RG_1RC1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3890_13 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RA0LB_0LD1RE_0RA1RF_0RG1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LA0RB_0RD1LE_0LA1LF_0LG1LD_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3890_14 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RD0LB_0RA1RE_0LA1RF_0RG1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LD0RB_0LA1LE_0RA1LF_0LG1LD_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3890_15 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LD1LC_1RE0RB_1LF---_0LG0LF_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0RD1RC_1LE0LB_1RF---_0RG0RF_1LG1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3890_16 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LF1LD_1LA1LE_---0LC_1RG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1RF1RD_1RA1RE_---0RC_1LG0RF_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3890_17 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LE1RA_1RE0RC_1LF1LB_0RC0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RE1LA_1LE0LC_1RF1RB_0LC0RE_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3890_18 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RA1RA_1LE0RC_1RA0LF_1RB0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1LA1LA_1RE0LC_1LA0RF_1LB0RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3890_19 : ~halts (TM_from_str "1RB1RD_1RC0LA_0LA1RG_1LE0RA_0LB1LF_1LB0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_0RA1LG_1RE0LA_0RB1RF_1RB0RE_---0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3890_20 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA0RB_1RE0RF_1LF0RG_1LB0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA0LB_1LE0LF_1RF0LG_1RB0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3890_21 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LC1LA_1LE0LD_1RF1LB_1RG1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RC1RA_1RE0RD_1LF1RB_1LG1LF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3890_22 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD0RE_1RA0LE_1LD0LF_0LG0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_0RD0LE_1LA0RE_1RD0RF_0RG0LB_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3890_23 : ~halts (TM_from_str "1RB1RE_0LB1RC_0LD1RG_1RA1LE_1LD0LF_1LE0RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1LC_0RD1LG_1LA1RE_1RD0RF_1RE0LD_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3890_24 : ~halts (TM_from_str "1RB1RE_0LC0LG_1LD1LB_0RE1RA_1LF1RD_1LC1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RG_1RD1RB_0LE1LA_1RF1LD_1RC1LF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
