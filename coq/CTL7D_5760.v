(* CTL7D_5760.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5760) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5760_00 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA1LD_0RD0LC_1LF1RG_1LF0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1LA1RD_0LD0RC_1RF1LG_1RF0RA_---0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5760_01 : ~halts (TM_from_str "1RB0RE_1LC1LD_1LA0LB_0RG0LE_1RF0LD_0RA1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_1RA0RB_0LG0RE_1LF0RD_0LA1LE_1RF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5760_02 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LA0LD_1RE1LF_1LA0RE_1LG0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RA0RD_1LE1RF_1RA0LE_1RG0RC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5760_03 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RD0LD_1LA1LF_1RB1RA_1LG0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1LD0RD_1RA1RF_1LB1LA_1RG0RC_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5760_04 : ~halts (TM_from_str "1RB0RE_1RC0LG_0RD1RA_1LD1LE_1RF1LE_---1RB_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_0LD1LA_1RD1RE_1LF1RE_---1LB_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5760_05 : ~halts (TM_from_str "1RB0RF_0LB1RC_1LB1RD_0RC0RE_1LE0RA_0RG0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1LC_1RB1LD_0LC0LE_1RE0LA_0LG0LD_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5760_06 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RD1LD_1LE0LE_0RA0LD_1RC1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_1LD1RD_1RE0RE_0LA0RD_1LC1LG_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5760_07 : ~halts (TM_from_str "1RB0RF_0LC1RE_0LD1LB_1LE0RG_0RA0RC_1RC---_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0RD1RB_1RE0LG_0LA0LC_1LC---_1LD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5760_08 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD---_0LD1RA_1LE1RF_0RG0LA_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD---_0RD1LA_1RE1LF_0LG0RA_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5760_09 : ~halts (TM_from_str "1RB0RF_1LC0LA_---1LD_0RE1LB_0RF1RF_1LG1RE_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_---1RD_0LE1RB_0LF1LF_1RG1LE_0RD1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5760_10 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LG0LD_1LE1RE_1RB0LE_1LB1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RG0RD_1RE1LE_1LB0RE_1RB1LB_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5760_11 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RE0LD_1LA1LE_0RA0LC_1LG0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LE0RD_1RA1RE_0LA0RC_1RG0LG_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5760_12 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0LC_0LE0LC_1RA1RF_0RG---_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0RC_0RE0RC_1LA1LF_0LG---_1RF1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5760_13 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LC0LD_0LD1RA_1LE0RA_0RG0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1RC0RD_0RD1LA_1RE0LA_0LG0LB_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5760_14 : ~halts (TM_from_str "1RB0RF_1RC1LG_1LD0RG_1LE0LE_0RA0LD_0RA---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RG_1RD0LG_1RE0RE_0LA0RD_0LA---_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5760_15 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD---_1RE0RF_1LE0LB_1LF0RA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB1LC_1LD---_1LE0LF_1RE0RB_1RF0LA_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5760_16 : ~halts (TM_from_str "1RB0RG_0RC---_0RD0RA_1LE0LB_0LE1LF_1LG1RC_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_0LD0LA_1RE0RB_0RE1RF_1RG1LC_1LE0LE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5760_17 : ~halts (TM_from_str "1RB0RG_0RC---_0RD0RA_1LE0RC_0LE1LF_1LG1RC_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_0LD0LA_1RE0LC_0RE1RF_1RG1LC_1LE0LE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5760_18 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0RD_1RC0LE_0LE1LF_0LF1RA_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0LD_1LC0RE_0RE1RF_0RF1LA_0LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5760_19 : ~halts (TM_from_str "1RB0RG_0RC0RG_1RD---_1LE1LD_0LB1LF_0LF1RA_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LG_1LD---_1RE1RD_0RB1RF_0RF1LA_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5760_20 : ~halts (TM_from_str "1RB0RG_0RC1LA_0RD0LF_1LE0RF_0LE1RA_0LG---_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RA_0LD0RF_1RE0LF_0RE1LA_0RG---_1RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5760_21 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RC0RD_0RA1LE_0LF---_0LB1LE_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0LC0LD_0LA1RE_0RF---_0RB1RE_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5760_22 : ~halts (TM_from_str "1RB0RG_1LC1LB_0RF1LD_1RE0LD_1RA1RE_1RE0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_0LF1RD_1LE0RD_1LA1LE_1LE0LA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5760_23 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RA0LD_1LE1LF_1RC---_1LG0LC_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0LA0RD_1RE1RF_1LC---_1RG0RC_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5760_24 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0RF_1LD0LE_0LE1RB_1LF0RA_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD0LF_1RD0RE_0RE1LB_1RF0LA_0LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
