(* CTL7D_494.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 494) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_494_00 : ~halts (TM_from_str "1RB0LG_1LC0LA_0LD1LB_1RE0LF_1RF1RD_1RB0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RA_0RD1RB_1LE0RF_1LF1LD_1LB0LE_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_494_01 : ~halts (TM_from_str "1RB0LG_1LC0LA_1RD0LB_1RB1RE_1LF1RB_---0RG_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RA_1LD0RB_1LB1LE_1RF1LB_---0LG_1RE0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_494_02 : ~halts (TM_from_str "1RB0LG_1LC0LB_0RD1LA_1LE1RD_---0LF_1RC1RB_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RB_0LD1RA_1RE1LD_---0RF_1LC1LB_1LD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_494_03 : ~halts (TM_from_str "1RB0LG_1LC0LC_0LD1LB_0RE1RA_1RF---_1RA0RD_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RC_0RD1RB_0LE1LA_1LF---_1LA0LD_0LB0LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_494_04 : ~halts (TM_from_str "1RB0LG_1LC0LD_---0LD_1LE1LB_1RF1RG_1LE1RE_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_---0RD_1RE1RB_1LF1LG_1RE1LE_0LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_494_05 : ~halts (TM_from_str "1RB0LG_1LC0LD_0LD0LC_0LE0LA_1RE1RF_0RA---_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_0RD0RC_0RE0RA_1LE1LF_0LA---_0LD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_494_06 : ~halts (TM_from_str "1RB0LG_1LC0LD_0LD0LC_0LE0LA_1RE1RF_0RA---_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_0RD0RC_0RE0RA_1LE1LF_0LA---_1LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_494_07 : ~halts (TM_from_str "1RB0LG_1LC0LD_0LE1LD_1LB0RF_1RA0LA_1RA1LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_0RE1RD_1RB0LF_1LA0RA_1LA1RB_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_494_08 : ~halts (TM_from_str "1RB0LG_1LC0LD_1LA1RD_0RE0LD_0RF---_1RC0RC_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_1RA1LD_0LE0RD_0LF---_1LC0LC_0RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_494_09 : ~halts (TM_from_str "1RB0LG_1LC0LD_1LA1RD_0RE0LD_0RF---_1RC0RC_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_1RA1LD_0LE0RD_0LF---_1LC0LC_0RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_494_10 : ~halts (TM_from_str "1RB0LG_1LC0LD_1LA1RD_0RE0LD_0RF---_1RC0RC_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_1RA1LD_0LE0RD_0LF---_1LC0LC_0RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_494_11 : ~halts (TM_from_str "1RB0LG_1LC0LD_1LA1RD_0RE0LD_0RF---_1RC0RC_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_1RA1LD_0LE0RD_0LF---_1LC0LC_0RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_494_12 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RA1RD_0RG1LE_---0LF_0LG1LB_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_1LA1LD_0LG1RE_---0RF_0RG1RB_0RC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_494_13 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RD0RC_1LE0RE_1RA0LF_1LD---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_1LD0LC_1RE0LE_1LA0RF_1RD---_1RC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_494_14 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RE0LD_0RE---_1RF1LE_0RB1LA_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_1LE0RD_0LE---_1LF1RE_0LB1RA_1LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_494_15 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RF1LA_0LF1RE_0RB0RC_1LB0RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_1LF1RA_0RF1LE_0LB0LC_1RB0LD_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_494_16 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RF1LA_1RA1RE_0RC---_1RD1RB_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_1LF1RA_1LA1LE_0LC---_1LD1LB_0RF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_494_17 : ~halts (TM_from_str "1RB0LG_1LC0LE_0LA1LD_0LE1LC_1RF0LE_1RA1LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_0RA1RD_0RE1RC_1LF0RE_1LA1RE_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_494_18 : ~halts (TM_from_str "1RB0LG_1LC0LE_1LF1LD_0RB1LA_0RF---_1RD0RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_1RF1RD_0LB1RA_0LF---_1LD0LG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_494_19 : ~halts (TM_from_str "1RB0LG_1LC0LE_1LF1LD_0RB1LA_0RF---_1RD1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_1RF1RD_0LB1RA_0LF---_1LD1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_494_20 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RE0LD_0RB1LF_1RB0RC_1LD0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_1LE0RD_0LB1RF_1LB0LC_1RD0RA_---0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_494_21 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RF1RD_0RC1LB_1RD0LA_1LG---_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_1LF1LD_0LC1RB_1LD0RA_1RG---_1RD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_494_22 : ~halts (TM_from_str "1RB0LG_1LC0LF_0LA1LD_1RE0RE_1RA1LB_1RE0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_0RA1RD_1LE0LE_1LA1RB_1LE0RF_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_494_23 : ~halts (TM_from_str "1RB0LG_1LC0LF_0LE1LD_0LB0LA_1RE0RB_1RA0RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_0RE1RD_0RB0RA_1LE0LB_1LA0LC_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_494_24 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RD1LB_1LA0RE_---0RF_0LG0RC_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1LD1RB_1RA0LE_---0LF_0RG0LC_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
