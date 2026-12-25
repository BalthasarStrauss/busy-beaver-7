(* CTL7D_639.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 639) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_639_00 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1LC_1LA0LB_1RG0LC_0RC1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD1RC_1RA0RB_1LG0RC_0LC1LA_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_639_01 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1LC_1LE0RA_1LF0LD_1RD0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD1RC_1RE0LA_1RF0RD_1LD0RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_639_02 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1LD_1LE0LC_1RA0LD_1RG---_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD1RD_1RE0RC_1LA0RD_1LG---_0LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_639_03 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1LF_0LA1LG_0LC1RC_1RB0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD1RF_0RA1RG_0RC1LC_1LB0RE_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_639_04 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RE_1LE1RG_1RA1LB_---0LC_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD1LE_1RE1LG_1LA1RB_---0RC_1RF1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_639_05 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RG_1LA0LB_1RA0LC_1RE1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD1LG_1RA0RB_1LA0RC_1LE1LA_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_639_06 : ~halts (TM_from_str "1RB0RE_0RC0RF_1RD---_1LE0LD_1RA1LF_0RD0LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1LD---_1RE0RD_1LA1RF_0LD0RG_1RF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_639_07 : ~halts (TM_from_str "1RB0RE_0RC0RF_1RD---_1LE1RE_1LF0LD_0RG0LE_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1LD---_1RE1LE_1RF0RD_0LG0RE_0LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_639_08 : ~halts (TM_from_str "1RB0RE_0RC0RF_1RD1LE_1LE0LF_1RA0LD_1LG1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1LD1RE_1RE0RF_1LA0RD_1RG1RD_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_639_09 : ~halts (TM_from_str "1RB0RE_0RC0RG_0LD0RA_1LE0LG_1RC1RF_---1LD_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_0RD0LA_1RE0RG_1LC1LF_---1RD_1RD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_639_10 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD---_1LA0LB_1RA0LF_1LD1LC_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD---_1RA0RB_1LA0RF_1RD1RC_0LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_639_11 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD---_1LE1RA_1LA0LF_0LB0RA_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD---_1RE1LA_1RA0RF_0RB0LA_1LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_639_12 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD0RA_0LE0LD_1LB0RF_1LD---_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD0LA_0RE0RD_1RB0LF_1RD---_1LG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_639_13 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RA_0LE---_1LB0LF_1LE1RD_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD1LA_0RE---_1RB0RF_1RE1LD_0LF1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_639_14 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RC_1RE0LD_1LF1LE_1RA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD1LC_1LE0RD_1RF1RE_1LA0RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_639_15 : ~halts (TM_from_str "1RB0RE_0RC0RG_1RD0LA_0LE0RG_1LF1LE_1LB0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1LD0RA_0RE0LG_1RF1RE_1RB0RC_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_639_16 : ~halts (TM_from_str "1RB0RE_0RC0RG_1RD1LG_1LE1LF_1RA0LD_0LF0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1LD1RG_1RE1RF_1LA0RD_0RF0RE_1LE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_639_17 : ~halts (TM_from_str "1RB0RE_0RC0RG_1RD1RA_1RE---_1LF0RF_1LG1RG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1LD1LA_1LE---_1RF0LF_1RG1LG_0RA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_639_18 : ~halts (TM_from_str "1RB0RE_0RC1LB_0RD1LG_1RE---_0LF1RA_0LC1LG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RB_0LD1RG_1LE---_0RF1LA_0RC1RG_1RF0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_639_19 : ~halts (TM_from_str "1RB0RE_0RC1LB_1LD0LC_0RD1LE_1LF0RF_1RG0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RB_1RD0RC_0LD1RE_1RF0LF_1LG0LC_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_639_20 : ~halts (TM_from_str "1RB0RE_0RC1LB_1RD1LF_1LA1RG_---0LF_1RG0LG_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RB_1LD1RF_1RA1LG_---0RF_1LG0RG_0LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_639_21 : ~halts (TM_from_str "1RB0RE_0RC1LC_0LD0RG_1LE0LF_1RA0LB_1LD---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RC_0RD0LG_1RE0RF_1LA0RB_1RD---_1RG0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_639_22 : ~halts (TM_from_str "1RB0RE_0RC1LC_0RD0LA_1LD1RE_1LF1LA_0LG---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RC_0LD0RA_1RD1LE_1RF1RA_0RG---_1RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_639_23 : ~halts (TM_from_str "1RB0RE_0RC1LC_1LD0RA_0LE0LF_1RG0LF_0LC0RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RC_1RD0LA_0RE0RF_1LG0RF_0RC0LB_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_639_24 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD0RD_1RA0LF_1RF---_0LG0RD_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RD_1RD0LD_1LA0RF_1LF---_0RG0LD_0RB1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
