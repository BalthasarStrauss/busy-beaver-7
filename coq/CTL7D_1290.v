(* CTL7D_1290.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1290) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1290_00 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LD0LB_1RB1LF_0LD0RA_1LG---_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RD0RB_1LB1RF_0RD0LA_1RG---_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1290_01 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LD0LB_1RB1RF_0RD0RA_0LA0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RD0RB_1LB1LF_0LD0LA_0RA0RF_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1290_02 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LD0LB_1RB1RF_0RD0RE_0LA0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RD0RB_1LB1LF_0LD0LE_0RA0RF_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1290_03 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LD0LC_1RB1RD_1RF---_1RA1RF_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RD0RC_1LB1LD_1LF---_1LA1LF_1RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1290_04 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LD0LC_1RE0LA_0RF0RA_1LF1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RD0RC_1LE0RA_0LF0LA_1RF1RB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1290_05 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LD0RC_0LE1LG_1RF0LC_0RB0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RD0LC_0RE1RG_1LF0RC_0LB0LA_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1290_06 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LD1LD_1LA0LB_0LB0RF_0RD1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RD1RD_1RA0RB_0RB0LF_0LD1LF_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1290_07 : ~halts (TM_from_str "1RB1LG_1LC0RE_1RB1LD_1LA0LB_0LB0RF_0RD1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1LB1RD_1RA0RB_0RB0LF_0LD1LF_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1290_08 : ~halts (TM_from_str "1RB1LG_1LC0RE_1RF0LD_1LA0RF_1RD---_1RA0RC_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1LF0RD_1RA0LF_1LD---_1LA0LC_0RA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1290_09 : ~halts (TM_from_str "1RB1LG_1LC0RE_1RG1LD_0LE0LC_1RA1RF_0RD---_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1LG1RD_0RE0RC_1LA1LF_0LD---_1LG0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1290_10 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_0LE0LG_0RF1LC_1RA0LF_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_---0RD_0RE0RG_0LF1RC_1LA0RF_0RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1290_11 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_1LE1LA_1LA0RG_1LD1RF_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_---0RD_1RE1RA_1RA0LG_1RD1LF_1RC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1290_12 : ~halts (TM_from_str "1RB1LG_1LC0RF_---1LD_1LE0LB_1LA1RE_0RA1RD_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_---1RD_1RE0RB_1RA1LE_0LA1LD_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1290_13 : ~halts (TM_from_str "1RB1LG_1LC0RF_---1LD_1LE1RD_1LA0LA_0LD0RA_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_---1RD_1RE1LD_1RA0RA_0RD0LA_1LB1RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1290_14 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LD0LC_0LE0LA_0LF---_1LA1RF_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0RD0RC_0RE0RA_0RF---_1RA1LF_0RD1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1290_15 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LD1LD_0LE1LF_1LA---_1RA0LC_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0RD1RD_0RE1RF_1RA---_1LA0RC_0RB0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1290_16 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LD1LD_1LE1LF_0LF---_1RA0LC_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0RD1RD_1RE1RF_0RF---_1LA0RC_0RB0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1290_17 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LE1LD_1LB1LC_1RA0LA_0LD1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0RE1RD_1RB1RC_1LA0RA_0RD1LA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1290_18 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RA0LD_1LE---_0LC0LD_0RG0LC_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0LA0RD_1RE---_0RC0RD_0LG0RC_1RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1290_19 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RA0LD_1LE---_0LC0LD_0RG1RB_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0LA0RD_1RE---_0RC0RD_0LG1LB_1RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1290_20 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RB1LD_0LE1LB_1LA---_1RA0LE_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0LB1RD_0RE1RB_1RA---_1LA0RE_0LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1290_21 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RB1LD_0LE1LB_1LA---_1RA0LE_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0LB1RD_0RE1RB_1RA---_1LA0RE_0LD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1290_22 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RB1LD_0LE1LB_1LA---_1RA0LE_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0LB1RD_0RE1RB_1RA---_1LA0RE_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1290_23 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RB1LD_0LE1LB_1LA---_1RA0LG_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0LB1RD_0RE1RB_1RA---_1LA0RG_0LD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1290_24 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RE0LD_1LE1LC_1LA0LE_1RB0RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0LE0RD_1RE1RC_1RA0RE_1LB0LC_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
