(* CTL7D_4578.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4578) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4578_00 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0LD_1LE1LC_0RF0LA_0RB1RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RF0RD_1RE1RC_0LF0RA_0LB1LG_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4578_01 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RB_1RG0LE_1RF0LB_1RD1RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LB_1LG0RE_1LF0RB_1LD1LA_0LC0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4578_02 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_0LE0RG_1LE0LF_0LA0LB_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_0LD0LC_0RE0LG_1RE0RF_0RA0RB_1RF0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4578_03 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LD0RC_0LE1RE_1LA1RC_1RG---_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LF_1RD0LC_0RE1LE_1RA1LC_1LG---_0LD0LF") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4578_04 : ~halts (TM_from_str "1RB0LC_1LB0RA_1LD1RA_1RE1LC_1RG0RF_1LF0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB0LA_1RD1LA_1LE1RC_1LG0LF_1RF0RD_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4578_05 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD1RA_1LE1RG_0LF1LE_0RC1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1LD1LA_1RE1LG_0RF1RE_0LC1RF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4578_06 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_0LE0LG_0LG0LF_0RC---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_0RE0RG_0RG0RF_0LC---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4578_07 : ~halts (TM_from_str "1RB0LD_1LC---_1LE0RD_1LG0RC_1RF0LF_1RE1LA_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1RE0LD_1RG0LC_1LF0RF_1LE1RA_1LC0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4578_08 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LB0RF_1RE1LE_0LA0LE_0RG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RD_1RB0LF_1LE1RE_0RA0RE_0LG---_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4578_09 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RD_1LG0RE_0LA0RF_1LD1LB_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD0LD_1RG0LE_0RA0LF_1RD1RB_0RE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4578_10 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RF_1LE---_0LE0LA_0RF1RB_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LF_1RE---_0RE0RA_0LF1LB_0LG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4578_11 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LE1RD_---0RB_0LE0LA_0RF1RB_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RE1LD_---0LB_0RE0RA_0LF1LB_0LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4578_12 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LG0RB_0LE1LC_1RF1LF_1RA1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RD_1RG0LB_0RE1RC_1LF1RF_1LA1RD_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4578_13 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE0RD_0LF1LA_0LC0LD_1RA0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LB_1RE0LD_0RF1RA_0RC0RD_1LA0RG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4578_14 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0RG_0RF1LE_0LD0RB_1RA1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_1RD0LG_0LF1RE_0RD0LB_1LA1RC_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4578_15 : ~halts (TM_from_str "1RB0RB_1LC---_1RD0RA_0RD0RE_1LF0LC_0LF1LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC---_1LD0LA_0LD0LE_1RF0RC_0RF1RG_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4578_16 : ~halts (TM_from_str "1RB0RD_0LC1RA_1LA1LD_0LE1LF_0RB1LE_0LE1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LA_1RA1RD_0RE1RF_0LB1RE_0RE1RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4578_17 : ~halts (TM_from_str "1RB0RD_1RC0LD_0RD1RE_1LE0LA_0RF---_0LG1LF_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_0LD1LE_1RE0RA_0LF---_0RG1RF_0LB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4578_18 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LD1RG_1RC1RA_1LF0LA_0LG---_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1RD1LG_1LC1LA_1RF0RA_0RG---_0LD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4578_19 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD1RG_1RE1LD_0LF1LE_0RB1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_1RD1LG_1LE1RD_0RF1RE_0LB1RF_---1LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4578_20 : ~halts (TM_from_str "1RB1LA_1LA0LC_---1RD_0RD0RE_1LF0LB_0LF1LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0RC_---1LD_0LD0LE_1RF0RB_0RF1RG_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4578_21 : ~halts (TM_from_str "1RB1LB_1RC1RF_1LD1RE_1LB1LD_---0RC_1RA0LG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LF_1RD1LE_1RB1RD_---0LC_1LA0RG_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4578_22 : ~halts (TM_from_str "1RB1LC_0LC1RG_1LF1RD_1RE0LC_1LA0RD_---0LE_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LG_1RF1LD_1LE0RC_1RA0LD_---0RE_1LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4578_23 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LD1RG_0RF1LE_1RF1LA_1LB0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1LC_1RD1LG_0LF1RE_1LF1RA_1RB0LD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4578_24 : ~halts (TM_from_str "1RB1LD_0LC1LB_0RD1LA_1LE0RG_1RF0LB_---1RD_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RB_0LD1RA_1RE0LG_1LF0RB_---1LD_1LF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
