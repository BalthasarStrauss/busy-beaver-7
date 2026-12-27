(* CTL7D_3135.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3135) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3135_00 : ~halts (TM_from_str "1RB1RD_1RC0LB_1LA---_1LE0LE_1RG1LF_1LD0RA_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RB_1RA---_1RE0RE_1LG1RF_1RD0LA_0LD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3135_01 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LD0LF_0RG1RE_---0LC_1LC1LC_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_1RD0RF_0LG1LE_---0RC_1RC1RC_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3135_02 : ~halts (TM_from_str "1RB1RE_0LC0RA_1RG1LD_1RE0LC_---0RF_1RC0LB_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_1LG1RD_1LE0RC_---0LF_1LC0RB_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3135_03 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RE1LD_1LB0LD_1RF---_1RA0RG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LC_1LE1RD_1RB0RD_1LF---_1LA0LG_0LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3135_04 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD0LE_1LA0RB_1LD1LF_1LG1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD0RE_1RA0LB_1RD1RF_1RG1RC_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3135_05 : ~halts (TM_from_str "1RB1RE_1LC---_0LF1RD_0LF1LE_1LD0RA_0LG0RB_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0RF1LD_0RF1RE_1RD0LA_0RG0LB_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3135_06 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF0RG_1LD1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF0LG_1RD1LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3135_07 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF1RG_1LD1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF1LG_1RD1LA_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3135_08 : ~halts (TM_from_str "1RB1RE_1LC0LD_0LG1LD_1RA0LB_0RG1RF_1RG---_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_0RG1RD_1LA0RB_0LG1LF_1LG---_0LD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3135_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_---0LD_1RE0LE_1RF1LC_1LG1LB_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_---0RD_1LE0RE_1LF1RC_1RG1RB_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3135_10 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_0RG1RF_0RC---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_0LG1LF_0LC---_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3135_11 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LG_1RC1RF_0RC---_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RG_1LC1LF_0LC---_1RB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3135_12 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA1LD_1LB1RG_1RA1RF_---0RC_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA1RD_1RB1LG_1LA1LF_---0LC_1RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3135_13 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LD_1RE0LC_1RB0RG_1RA0RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD0RD_1LE0RC_1LB0LG_1LA0LD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3135_14 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RD1LD_1RA0LC_1RF0RC_0RC1LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1LD1RD_1LA0RC_1LF0LC_0LC1RB_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3135_15 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA0LD_0LF1RG_1RF0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA0RD_0RF1LG_1LF0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3135_16 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA0RE_1LF0RG_0LB0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA0LE_1RF0LG_0RB0RF_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3135_17 : ~halts (TM_from_str "1RB1RE_1LC1RG_---1LD_1LE0RG_0LF0LD_0RA0LE_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_---1RD_1RE0LG_0RF0RD_0LA0RE_0LF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3135_18 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1LA_0RF1LE_0LD0LE_0LC0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1RA_0LF1RE_0RD0RE_0RC0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3135_19 : ~halts (TM_from_str "1RB1RE_1RC1RF_1RD0LE_1LA1LD_1LD1LC_---0RG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LF_1LD0RE_1RA1RD_1RD1RC_---0LG_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3135_20 : ~halts (TM_from_str "1RB1RF_0LC1RE_---1LD_1RE0LA_0RF0RD_0LG1RA_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LE_---1RD_1LE0RA_0LF0LD_0RG1LA_1RG0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3135_21 : ~halts (TM_from_str "1RB1RF_0RC0RA_0LD0LG_1LE1RD_0RD0LF_1LA0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_0RD0RG_1RE1LD_0LD0RF_1RA0LB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3135_22 : ~halts (TM_from_str "1RB1RF_0RC0RE_1LD0LG_0LE0LD_1RF0LC_0RA1RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LE_1RD0RG_0RE0RD_1LF0RC_0LA1LC_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3135_23 : ~halts (TM_from_str "1RB1RF_0RC1LA_1LD1RA_1LE1LA_1LB0LD_0RG0RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RA_1RD1LA_1RE1RA_1RB0RD_0LG0LC_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3135_24 : ~halts (TM_from_str "1RB1RF_0RC1LC_1LD1LE_0RC1LG_1RA0LA_1LB0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RC_1RD1RE_0LC1RG_1LA0RA_1RB0LD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
