(* CTL7D_4665.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4665) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4665_00 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD---_0RE0RA_1LF1RE_1LG0LE_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD---_0LE0LA_1RF1LE_1RG0RE_1LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4665_01 : ~halts (TM_from_str "1RB1RA_1LC0LD_0RF1LD_1RC1LE_0RA0LB_1RE1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_0LF1RD_1LC1RE_0LA0RB_1LE1LG_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4665_02 : ~halts (TM_from_str "1RB1RA_1LC0LD_1RF1LD_0RA1LE_0RC0LB_1RG0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_1LF1RD_0LA1RE_0LC0RB_1LG0LC_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4665_03 : ~halts (TM_from_str "1RB1RA_1LC1RG_1LF1LD_1RA1RE_1LC0RE_0LC1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_1RF1RD_1LA1LE_1RC0LE_0RC1LE_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4665_04 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LE_1LE0RG_0RE1LF_1LE0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RE_1RE0LG_0LE1RF_1RE0RA_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4665_05 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LE_1LE0RG_1LE1LF_1LE0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RE_1RE0LG_1RE1RF_1RE0RA_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4665_06 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LE_1LE1RG_1LE1LF_1LE0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RE_1RE1LG_1RE1RF_1RE0RA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4665_07 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD1RG_1LE0LE_1RB0LD_0LF0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD1LG_1RE0RE_1LB0RD_0RF0LA_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4665_08 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RG0RD_1LE1RD_1RF1LF_1LC0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1LG0LD_1RE1LD_1LF1RF_1RC0RE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4665_09 : ~halts (TM_from_str "1RB1RC_1RC1LC_1LD0RA_1LG1LE_1LB0LF_1LE1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RC_1RD0LA_1RG1RE_1RB0RF_1RE1LB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4665_10 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_1LF1RF_0RC0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_1RF1LF_0LC0RG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4665_11 : ~halts (TM_from_str "1RB1RE_1RC1LD_0RD1RA_1LA0LE_1RF0LD_0RC0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0LD1LA_1RA0RE_1LF0RD_0LC0LG_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4665_12 : ~halts (TM_from_str "1RB1RF_0LC0RC_0RG1LD_1LE0LC_1RA0RG_---1RA_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LC_0LG1RD_1RE0RC_1LA0LG_---1LA_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4665_13 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RA1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LA1LG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4665_14 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_1RG---_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_1LG---_1RD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4665_15 : ~halts (TM_from_str "1RB1RF_1RC0RE_0RD0LE_1LE1RD_1LF1LC_1RG0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_0LD0RE_1RE1LD_1RF1RC_1LG0LE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4665_16 : ~halts (TM_from_str "1RB1RF_1RC0RG_0RD1LC_1LE1RA_1LA1LE_1RD0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_0LD1RC_1RE1LA_1RA1RE_1LD0RC_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4665_17 : ~halts (TM_from_str "1RB1RF_1RC1LB_0LD0RB_1RA0LE_1LD1LE_0RG0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_0RD0LB_1LA0RE_1RD1RE_0LG0LA_---1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4665_18 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LD1LB_1LA0RA_0RA1RF_1LC0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LE_0RD1RB_1RA0LA_0LA1LF_1RC0LE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4665_19 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD1LC_1RE1RG_---0RF_0RG1LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RD1RC_1LE1LG_---0LF_0LG1RF_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4665_20 : ~halts (TM_from_str "1RB1RG_1LC0RG_---1LD_1LE1LB_0RF1LE_1RG1RA_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_---1RD_1RE1RB_0LF1RE_1LG1LA_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4665_21 : ~halts (TM_from_str "1RB1RG_1LC0RG_---1LD_1RE1LB_0RF1LE_1RG1RA_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_---1RD_1LE1RB_0LF1RE_1LG1LA_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4665_22 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1LD_1LE1LC_1RF0LE_0RA1RF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0RD1RD_1RE1RC_1LF0RE_0LA1LF_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4665_23 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0LD_1RE1LC_0LF---_0RG1LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0RD_1LE1RC_0RF---_0LG1RF_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4665_24 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD1RE_0RB0LD_1LF1LE_0RA1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD1LE_0LB0RD_1RF1RE_0LA1LB_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
