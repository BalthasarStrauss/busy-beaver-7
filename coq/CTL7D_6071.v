(* CTL7D_6071.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6071) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6071_00 : ~halts (TM_from_str "1RB0RC_1LA1RA_0RE1LD_0LC1LG_0RF0LB_---0RB_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LA_0LE1RD_0RC1RG_0LF0RB_---0LB_1LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6071_01 : ~halts (TM_from_str "1RB0RC_1LB1LC_1RD1LC_0RA1RE_---1RF_1RA0LG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1RC_1LD1RC_0LA1LE_---1LF_1LA0RG_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6071_02 : ~halts (TM_from_str "1RB0RC_1LC---_1RA0LD_0RB0LE_0LF0LE_0RG1LG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LA0RD_0LB0RE_0RF0RE_0LG1RG_0LA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6071_03 : ~halts (TM_from_str "1RB0RC_1LC0LE_0RA1LD_1RE0LB_1LG0RF_1LB1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_0LA1RD_1LE0RB_1RG0LF_1RB1LA_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6071_04 : ~halts (TM_from_str "1RB0RC_1LC0LE_0RA1LD_1RE0LG_---0RF_1LB1RA_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_0LA1RD_1LE0RG_---0LF_1RB1LA_1RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6071_05 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD1LC_0RE1LF_0RB1RB_1LG1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0RD1RC_0LE1RF_0LB1LB_1RG1RA_---0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6071_06 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RD1LD_1RB1LD_---1RF_1RA0LG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0LD1RD_1LB1RD_---1LF_1LA0RG_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6071_07 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RD1LC_0RA1RE_---1RF_1RA0LG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LD1RC_0LA1LE_---1LF_1LA0RG_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6071_08 : ~halts (TM_from_str "1RB0RC_1RC---_0RD0RD_1LE1RD_0LF1LG_0RA0LD_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_0LD0LD_1RE1LD_0RF1RG_0LA0RD_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6071_09 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD---_1LE0RE_0LB1RB_1LG1LE_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RF_0LD---_1RE0LE_0RB1LB_1RG1RE_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6071_10 : ~halts (TM_from_str "1RB0RC_1RC0LF_1LA0RD_1LE1RC_0LF---_0LG1LC_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RF_1RA0LD_1RE1LC_0RF---_0RG1RC_0RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6071_11 : ~halts (TM_from_str "1RB0RC_1RC0LG_0RD0LA_0RE0RF_1LF0RB_0LE0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RG_0LD0RA_0LE0LF_1RF0LB_0RE0LG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6071_12 : ~halts (TM_from_str "1RB0RC_1RC0RE_1LD1LF_0LD1RA_1LF1LG_1LE---_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LE_1RD1RF_0RD1LA_1RF1RG_1RE---_0LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6071_13 : ~halts (TM_from_str "1RB0RC_1RC1LF_1LD1RA_1LB1LE_0LG0LD_0RE1RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RF_1RD1LA_1RB1RE_0RG0RD_0LE1LC_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6071_14 : ~halts (TM_from_str "1RB0RC_1RC1RA_0LD1RD_0RA1LE_---0LF_0LD0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LA_0RD1LD_0LA1RE_---0RF_0RD0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6071_15 : ~halts (TM_from_str "1RB0RD_0LC1RF_---1RD_1LE1RG_1LF0RA_0LA0LE_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LF_---1LD_1RE1LG_1RF0LA_0RA0RE_1LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6071_16 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD---_0RE0LD_0RB1LF_0LF1RA_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LG_1RD---_0LE0RD_0LB1RF_0RF1LA_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6071_17 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE0LD_0RF---_0RB0RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE0RD_0LF---_0LB0LG_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6071_18 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE1LD_0RF0LD_0RB0RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE1RD_0LF0RD_0LB0LG_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6071_19 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RD1LB_1RG1RA_0LF1RG_0LB0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1LD1RB_1LG1LA_0RF1LG_0RB0RA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6071_20 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RF1RD_0RA1RE_1RC---_1LB1RC_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_1LF1LD_0LA1LE_1LC---_1RB1LC_0LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6071_21 : ~halts (TM_from_str "1RB0RD_1LC0RD_0LC1RA_0RE---_1LF0RG_0LE1RA_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LD_0RC1LA_0LE---_1RF0LG_0RE1LA_0LB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6071_22 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LD1RD_0RA1LE_0LB0LF_0LG1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_0RD1LD_0LA1RE_0RB0RF_0RG1RD_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6071_23 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LG0LD_1LE1LA_1LF---_0LC0LE_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LC_1RG0RD_1RE1RA_1RF---_0RC0RE_1LB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6071_24 : ~halts (TM_from_str "1RB0RD_1LC1RE_0RC0LD_0LE0LG_0RF1LD_1RA---_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_0LC0RD_0RE0RG_0LF1RD_1LA---_0RC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
