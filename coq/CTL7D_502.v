(* CTL7D_502.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 502) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_502_00 : ~halts (TM_from_str "1RB0LG_1LC1RF_---0LD_1LE1LA_1RC1LE_0RA1RA_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_---0RD_1RE1RA_1LC1RE_0LA1LA_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_502_01 : ~halts (TM_from_str "1RB0LG_1LC1RF_---1LD_1RE1LA_1LC0RB_1RE0RD_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_---1RD_1LE1RA_1RC0LB_1LE0LD_1LB0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_502_02 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LA1LD_1LE0LC_1RF1RC_1LA0RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RA1RD_1RE0RC_1LF1LC_1RA0LF_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_502_03 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LD0LC_1RD0RE_1RA0RB_---1RA_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RD0RC_1LD0LE_1LA0LB_---1LA_1RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_502_04 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LF0RD_---1LE_1LA0LE_0RB1RA_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RF0LD_---1RE_1RA0RE_0LB1LA_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_502_05 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RE0LD_1RC0LB_1RA1RE_1LD---_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0LE0RD_1LC0RB_1LA1LE_1RD---_1LD0LG") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_502_06 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LA1LD_1RE1LF_---0RF_1RE1RA_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RA1RD_1LE1RF_---0LF_1LE1LA_0LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_502_07 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LD1RD_0LE0RC_0RA0LC_0RE---_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RD1LD_0RE0LC_0LA0RC_0LE---_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_502_08 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LD1RD_0LE0RC_0RA0LC_0RE---_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RD1LD_0RE0LC_0LA0RC_0LE---_0RG1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_502_09 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LE0RD_0RG1RC_1LA0LC_---1RB_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RE0LD_0LG1LC_1RA0RC_---1LB_1RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_502_10 : ~halts (TM_from_str "1RB0LG_1LC1RG_0LE1RD_1LG1RC_1LF0RB_0LA1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LG_0RE1LD_1RG1LC_1RF0LB_0RA1RF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_502_11 : ~halts (TM_from_str "1RB0LG_1LC1RG_1LC0LD_1RE1LD_0RF0RC_1RA1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LG_1RC0RD_1LE1RD_0LF0LC_1LA1LD_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_502_12 : ~halts (TM_from_str "1RB0LG_1LC1RG_1LF1RD_---0RE_1RC0LA_0RA1LA_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LG_1RF1LD_---0LE_1LC0RA_0LA1RA_0RF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_502_13 : ~halts (TM_from_str "1RB0LG_1LC1RG_1RG0LD_1RE1LD_1LF0RA_---0LC_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LG_1LG0RD_1LE1RD_1RF0LA_---0RC_1LD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_502_14 : ~halts (TM_from_str "1RB0LG_1RC---_0LD1LG_1RF0LE_1LD1LC_1RA0RG_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0RD1RG_1LF0RE_1RD1RC_1LA0LG_1LD0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_502_15 : ~halts (TM_from_str "1RB0LG_1RC---_0RD1RB_1RE0LA_1LF0RD_0LA0LF_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD1LB_1LE0RA_1RF0LD_0RA0RF_1LE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_502_16 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RE_0LA1LC_0LA0RF_0RB1RE_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD0LE_0RA1RC_0RA0LF_0LB1LE_1RD0LD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_502_17 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RE_0LA1LC_0LA0RF_0RB1RE_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD0LE_0RA1RC_0RA0LF_0LB1LE_1RD0LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_502_18 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RE_0LA1LC_0LA0RF_0RB1RE_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD0LE_0RA1RC_0RA0LF_0LB1LE_1RD1LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_502_19 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0LF_1LE0RE_1RA1LC_0LA0LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD0RF_1RE0LE_1LA1RC_0RA0RC_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_502_20 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0LF_1LE0RE_1RA1LC_0LA0LC_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD0RF_1RE0LE_1LA1RC_0RA0RC_0RB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_502_21 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0LF_1RE1LD_1LC0RD_1LA1LD_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD0RF_1LE1RD_1RC0LD_1RA1RD_0RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_502_22 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RC_1RE0LE_1RF0LA_1LD0RG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD0LC_1LE0RE_1LF0RA_1RD0LG_1LA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_502_23 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1LC_1LE0RC_1RC0LF_1LA1LC_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD1RC_1RE0LC_1LC0RF_1RA1RC_0RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_502_24 : ~halts (TM_from_str "1RB0LG_1RC0LA_0LC1RD_0RE---_1RF1LE_1LG0RG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_0RC1LD_0LE---_1LF1RE_1RG0LG_0RA1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
