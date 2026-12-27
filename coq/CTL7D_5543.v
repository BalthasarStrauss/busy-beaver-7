(* CTL7D_5543.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5543) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5543_00 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0RG_1LE---_0LA1LF_0LG0LD_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0LG_1RE---_0RA1RF_0RG0RD_0LB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5543_01 : ~halts (TM_from_str "1RB0LG_0RC0LG_1RD1LC_1RE1RA_1LF---_0LC1LF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RG_1LD1RC_1LE1LA_1RF---_0RC1RF_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5543_02 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RB_1LE1LD_0RC1RF_0LD0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LB_1RE1RD_0LC1LF_0RD0RF_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5543_03 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0LE_0LE0RC_0RA0LF_1RG---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_1RD0RE_0RE0LC_0LA0RF_1LG---_1RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5543_04 : ~halts (TM_from_str "1RB0LG_0RC0RE_1RD1RF_1RE1RC_1LC---_0RB1LA_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1LD1LF_1LE1LC_1RC---_0LB1RA_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5543_05 : ~halts (TM_from_str "1RB0LG_0RC1LB_0LD0LA_0RE---_1LF0RB_0LG1LC_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RB_0RD0RA_0LE---_1RF0LB_0RG1RC_0LG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5543_06 : ~halts (TM_from_str "1RB0LG_0RC1LF_0RD1LE_1LE---_0LE1RA_1LA1LG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_0LD1RE_1RE---_0RE1LA_1RA1RG_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5543_07 : ~halts (TM_from_str "1RB0LG_0RC1LF_0RD1RC_1LE1RC_0LB0LE_0LA---_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_0LD1LC_1RE1LC_0RB0RE_0RA---_1LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5543_08 : ~halts (TM_from_str "1RB0LG_0RC1RG_0RD1LA_0RE0LC_0RF---_1LF0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LG_0LD1RA_0LE0RC_0LF---_1RF0RG_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5543_09 : ~halts (TM_from_str "1RB0LG_1LB0RC_1RD1RC_1RE0LF_1LF---_0RC1LA_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0LC_1LD1LC_1LE0RF_1RF---_0LC1RA_1LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5543_10 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LG0LD_0LE0LB_0RF1LD_0RB1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0RG0RD_0RE0RB_0LF1RD_0LB1LB_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5543_11 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LD1LB_0LE1RG_1LF---_1RD0RB_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RD1RB_0RE1LG_1RF---_1LD0LB_1RF0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5543_12 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1RB_1LE0LA_0LC1LF_1RF0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RD1LB_1RE0RA_0RC1RF_1LF0LC_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5543_13 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1RB_1LE1LA_0LC1LF_1RF0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RD1LB_1RE1RA_0RC1RF_1LF0LC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5543_14 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RD1LA_1RE1RD_0RF0LC_0LA---_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0LD1RA_1LE1LD_0LF0RC_0RA---_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5543_15 : ~halts (TM_from_str "1RB0LG_1LC1RB_1RF1LD_0LE1LG_1LF---_0RG1LA_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1LF1RD_0RE1RG_1RF---_0LG1RA_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5543_16 : ~halts (TM_from_str "1RB0LG_1LC1RF_---0LD_1LE1LA_0RF0LF_1RB0RA_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_---0RD_1RE1RA_0LF0RF_1LB0LA_1LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5543_17 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LC0RB_1LE1LF_0LA1LD_1RG---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1RC0LB_1RE1RF_0RA1RD_1LG---_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5543_18 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD1RB_---1LE_1LB1LA_0RB1LG_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1RD1LB_---1RE_1RB1RA_0LB1RG_0LC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5543_19 : ~halts (TM_from_str "1RB0LG_1RC0LF_1RD---_1RE0RF_0LE1LB_1LA0RC_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1LD---_1LE0LF_0RE1RB_1RA0LC_0RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5543_20 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD0RA_1LE1RB_0LF---_0RF1LA_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD0LA_1RE1LB_0RF---_0LF1RA_0RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5543_21 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RA_0RG0LE_1LF1LF_0LD0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LA_0LG0RE_1RF1RF_0RD0RF_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5543_22 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD0RC_1LE1RC_1LF1LD_0LG0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD0LC_1RE1LC_1RF1RD_0RG0RB_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5543_23 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RA_0RB0LE_1LF0RE_1LC0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LA_0LB0RE_1RF0LE_1RC0RG_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5543_24 : ~halts (TM_from_str "1RB0LG_1RC0RD_0RD1LD_1RE1LD_1LF1RA_---1LE_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_0LD1RD_1LE1RD_1RF1LA_---1RE_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
