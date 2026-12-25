(* CTL7D_555.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 555) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_555_00 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD---_1RE1RG_1LB0RF_1RA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD---_1LE1LG_1RB0LF_1LA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_555_01 : ~halts (TM_from_str "1RB0RC_0LA0LG_1LD1RB_0LE0LD_0RF1LC_1RF0RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0RG_1RD1LB_0RE0RD_0LF1RC_1LF0LC_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_555_02 : ~halts (TM_from_str "1RB0RC_0LA0LG_1LD1RF_1LE1LB_0LF0LD_1RA0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0RG_1RD1LF_1RE1RB_0RF0RD_1LA0RC_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_555_03 : ~halts (TM_from_str "1RB0RC_0LA0RA_1LD1RB_1LE---_1LF0LD_1LG1LB_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LA_1RD1LB_1RE---_1RF0RD_1RG1RB_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_555_04 : ~halts (TM_from_str "1RB0RC_0LA0RA_1LD1RD_1LE0RA_1LF0LD_0LG1LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LA_1RD1LD_1RE0LA_1RF0RD_0RG1RB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_555_05 : ~halts (TM_from_str "1RB0RC_0LA0RA_1LD1RD_1LE0RA_1LF0LD_1LG1LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LA_1RD1LD_1RE0LA_1RF0RD_1RG1RB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_555_06 : ~halts (TM_from_str "1RB0RC_0LA0RB_1LD1RA_1LE1LC_1LF0LD_1RA1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LB_1RD1LA_1RE1RC_1RF0RD_1LA1RG_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_555_07 : ~halts (TM_from_str "1RB0RC_0LA0RB_1LD1RA_1LE1LC_1LF0LD_1RA1LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LB_1RD1LA_1RE1RC_1RF0RD_1LA1RG_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_555_08 : ~halts (TM_from_str "1RB0RC_0LA0RD_1LD1LG_0LE1LD_1RF0LF_1RC0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LD_1RD1RG_0RE1RD_1LF0RF_1LC0RG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_555_09 : ~halts (TM_from_str "1RB0RC_0LA0RE_1LD0LB_0LE1LD_1RF0LF_1RC0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LE_1RD0RB_0RE1RD_1LF0RF_1LC0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_555_10 : ~halts (TM_from_str "1RB0RC_0LA0RE_1LD0LE_1LA1LD_0LF0RD_1RC0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LE_1RD0RE_1RA1RD_0RF0LD_1LC0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_555_11 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD0LB_0LE0LC_1LF0LG_1RB1RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LF_1RD0RB_0RE0RC_1RF0RG_1LB1LC_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_555_12 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD0LB_0LE0LC_1LF0LG_1RB1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LF_1RD0RB_0RE0RC_1RF0RG_1LB1LC_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_555_13 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD0LB_0LE0LC_1LF1LG_1RB1RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LF_1RD0RB_0RE0RC_1RF1RG_1LB1LC_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_555_14 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD1RB_1LE1LB_1LA0LD_1RG1RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LF_1RD1LB_1RE1RB_1RA0RD_1LG1LC_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_555_15 : ~halts (TM_from_str "1RB0RC_0LA0RF_1RD0LG_1RE1RB_0LB---_1LG0LA_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LF_1LD0RG_1LE1LB_0RB---_1RG0RA_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_555_16 : ~halts (TM_from_str "1RB0RC_0LA0RG_1RD---_1LE0LE_1RB0LF_1RE0LE_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LG_1LD---_1RE0RE_1LB0RF_1LE0RE_0RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_555_17 : ~halts (TM_from_str "1RB0RC_0LA1LC_1LD1RD_1LE0RA_1LF0LD_1LG1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1RC_1RD1LD_1RE0LA_1RF0RD_1RG1RB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_555_18 : ~halts (TM_from_str "1RB0RC_0LA1LD_1LA0LE_1LC1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1RD_1RA0RE_1RC1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_555_19 : ~halts (TM_from_str "1RB0RC_0LA1LD_1RD---_1RE1RF_1LB0RG_1LG0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1RD_1LD---_1LE1LF_1RB0LG_1RG0RG_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_555_20 : ~halts (TM_from_str "1RB0RC_0LA1LG_1LD1RC_0LE0LF_1RE0RC_---0LG_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1RG_1RD1LC_0RE0RF_1LE0LC_---0RG_0RB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_555_21 : ~halts (TM_from_str "1RB0RC_0LA1RE_1RD0LD_1LA0LE_1LC1RF_1RG---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LE_1LD0RD_1RA0RE_1RC1LF_1LG---_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_555_22 : ~halts (TM_from_str "1RB0RC_0LB0LC_1LD1LB_0LE0LG_1RE0RF_1LD1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RB0RC_1RD1RB_0RE0RG_1LE0LF_1RD1LF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_555_23 : ~halts (TM_from_str "1RB0RC_0LB1LC_0LD1LC_1RE0LE_0RF0LG_1LA0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RB1RC_0RD1RC_1LE0RE_0LF0RG_1RA0LC_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_555_24 : ~halts (TM_from_str "1RB0RC_0LB1LC_1RD0LD_1RG1LE_---0RF_0LC1LF_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RB1RC_1LD0RD_1LG1RE_---0LF_0RC1RF_1RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
