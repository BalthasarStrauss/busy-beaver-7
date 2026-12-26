(* CTL7D_1218.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1218) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1218_00 : ~halts (TM_from_str "1RB0RF_0RC0RE_1RD---_1LE1LG_1RA0LD_1RE1LE_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1LD---_1RE1RG_1LA0RD_1LE1RE_0RE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1218_01 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD---_1LE1LF_1LC0LD_1LD1RA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1LD---_1RE1RF_1RC0RD_1RD1LA_1RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1218_02 : ~halts (TM_from_str "1RB0RF_0RC1RC_1LD0RA_1RB1LE_0LA0LD_1RG0LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LC_1RD0LA_1LB1RE_0RA0RD_1LG0RE_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1218_03 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD1RD_1LE0LE_1RA1LD_---1RA_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD1LD_1RE0RE_1LA1RD_---1LA_0RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1218_04 : ~halts (TM_from_str "1RB0RF_1LC---_0LD0LC_1LE1RG_1RF0LE_1LG0RD_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RD0RC_1RE1LG_1LF0RE_1RG0LD_0RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1218_05 : ~halts (TM_from_str "1RB0RF_1LC---_0LF1RD_1RG0LE_1RA1RC_0LD1LF_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RF1LD_1LG0RE_1LA1LC_0RD1RF_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1218_06 : ~halts (TM_from_str "1RB0RF_1LC0LD_0RE1RD_0LB1LD_---1RF_1RG0RB_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_0LE1LD_0RB1RD_---1LF_1LG0LB_1LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1218_07 : ~halts (TM_from_str "1RB0RF_1LC0LD_1LD1LC_1RE1LB_1RG0RA_---0RD_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1RD1RC_1LE1RB_1LG0LA_---0LD_1RD0RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1218_08 : ~halts (TM_from_str "1RB0RF_1LC0LD_1LE1LD_1LB0LG_0RA1LC_1RE0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1RE1RD_1RB0RG_0LA1RC_1LE0RF_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1218_09 : ~halts (TM_from_str "1RB0RF_1LC0LE_---1LD_0RB1LB_1LF0RG_0LG0RC_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_---1RD_0LB1RB_1RF0LG_0RG0LC_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1218_10 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RD0LC_0RE0RF_0LE1LC_1RA0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LD0RC_0LE0LF_0RE1RC_1LA0LG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1218_11 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LD1LB_1RE0LC_1RG0RA_0RA0RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1RD1RB_1LE0RC_1LG0LA_0LA0LD_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1218_12 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LA0LD_0RB0LB_1RB1RA_0RG0LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RA0RD_0LB0RB_1LB1LA_0LG0RB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1218_13 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LF0LD_0LE1LC_1RC0RD_1RA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0RF0RD_0RE1RC_1LC0LD_1LA0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1218_14 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD1LB_0RE0LC_1LC1RA_1RA1RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RD1RB_0LE0RC_1RC1LA_1LA1LE_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1218_15 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LF0LD_1LE0LG_1LB0LA_1RA1RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_0RF0RD_1RE0RG_1RB0RA_1LA1LE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1218_16 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LG0LD_1LE1LB_1RA---_0RG1LF_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LB_1RG0RD_1RE1RB_1LA---_0LG1RF_1LE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1218_17 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LA0LD_1RE0LE_0RB0LF_1RG0RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0RA0RD_1LE0RE_0LB0RF_1LG0LC_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1218_18 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LA0LD_1RE0LE_0RB0LG_0RF1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0RA0RD_1LE0RE_0LB0RG_0LF1RB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1218_19 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD1RC_0RA0LE_0LE0LB_---1RD_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1RD1LC_0LA0RE_0RE0RB_---1LD_0LB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1218_20 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD---_1LE0RA_1LF0LG_0LG0LE_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RA_0LD---_1RE0LA_1RF0RG_0RG0RE_1LC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1218_21 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD1RA_1LE0LD_1LB1LE_0RG0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_1RD1LA_1RE0RD_1RB1RE_0LG0RF_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1218_22 : ~halts (TM_from_str "1RB0RF_1RC0RC_0RD1RC_1LE1RA_1LA0LG_---0LD_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_0LD1LC_1RE1LA_1RA0RG_---0RD_0RE0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1218_23 : ~halts (TM_from_str "1RB0RF_1RC0RD_0LD1LD_1RE0LC_0RG0RF_1RA1RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LD_0RD1RD_1LE0RC_0LG0LF_1LA1LD_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1218_24 : ~halts (TM_from_str "1RB0RF_1RC1LE_0LD1LA_1RG1LE_---0LF_1RD0LD_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_0RD1RA_1LG1RE_---0RF_1LD0RD_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
