(* CTL7D_2463.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2463) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2463_00 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LD1RC_1LA0LD_0RF1RG_---1LC_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_1RD1LC_1RA0RD_0LF1LG_---1RC_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2463_01 : ~halts (TM_from_str "1RB0LC_0LC1RE_0RG0LD_1LA1LA_0RF0RD_1LG0RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_0LG0RD_1RA1RA_0LF0LD_1RG0LC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2463_02 : ~halts (TM_from_str "1RB0LC_0RC0RD_0LD1LF_1RE0LD_0LF1RG_---1LA_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_0RD1RF_1LE0RD_0RF1LG_---1RA_1LD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2463_03 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1LA0RF_1RG1RA_0LD1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RF_1RA0LF_1LG1LA_0RD1LF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2463_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LA_1LE1RA_1RG0LF_0RE1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD1RA_1RE1LA_1LG0RF_0LE1RF_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2463_05 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LB1RE_1LG0RC_0RF0LD_1RB0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_0RB1LE_1RG0LC_0LF0RD_1LB0LA_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2463_06 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD0LA_0RE1LC_1RF0RG_0RA0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_0RD0RA_0LE1RC_1LF0LG_0LA0LB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2463_07 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LA_1LB---_0RF0LF_1RG0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RA_1RB---_0LF0RF_1LG0LA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2463_08 : ~halts (TM_from_str "1RB0LC_1LB1LA_0LD1LF_1RE1RB_0RF1RE_0LG0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RA_0RD1RF_1LE1LB_0LF1LE_0RG0LD_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2463_09 : ~halts (TM_from_str "1RB0LC_1LC0LD_0LA0RB_0RE---_1RF0LB_1RG0LF_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_0RA0LB_0LE---_1LF0RB_1LG0RF_0LB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2463_10 : ~halts (TM_from_str "1RB0LC_1LC0LE_1RD0LB_---0RE_1RF0LA_1RG1RF_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RE_1LD0RB_---0LE_1LF0RA_1LG1LF_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2463_11 : ~halts (TM_from_str "1RB0LC_1LC1LB_1LE0LD_1RE1LD_0RF0RA_1RG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RB_1RE0RD_1LE1RD_0LF0LA_1LG1LA_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2463_12 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RD1LC_0RG0RE_0LE1LA_1LE0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LD1RC_0LG0LE_0RE1RA_1RE0LC_---1LF") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2463_13 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LB1RD_0LF0RE_1LD1RD_0RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1RB1LD_0RF0LE_1RD1LD_0LA0RE_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2463_14 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA1LD_1LE0LF_1LC1LD_1LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA1RD_1RE0RF_1RC1RD_1RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2463_15 : ~halts (TM_from_str "1RB0LC_1RC0RD_0LD0LG_0RA0RE_1RF---_1LC0LB_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_0RD0RG_0LA0LE_1LF---_1RC0RB_0RF0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2463_16 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD---_0LG0RE_1LC1LA_0RE0RA_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD---_0RG0LE_1RC1RA_0LE0LA_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2463_17 : ~halts (TM_from_str "1RB0LC_1RC1LB_1RD1RG_1LE1RF_1LC0LE_0RA---_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RB_1LD1LG_1RE1LF_1RC0RE_0LA---_1LA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2463_18 : ~halts (TM_from_str "1RB0LC_1RC1LG_1LD0RE_1RB1LC_0LA0RF_0RB1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RG_1RD0LE_1LB1RC_0RA0LF_0LB1LE_---0RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2463_19 : ~halts (TM_from_str "1RB0LC_1RC1LG_1RD1LA_0RE0LG_0RF1RC_1RG---_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RG_1LD1RA_0LE0RG_0LF1LC_1LG---_1RC1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2463_20 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LA1LD_0LE1RF_1LC0LF_0LC0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RA1RD_0RE1LF_1RC0RF_0RC0RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2463_21 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RF_0LE1LD_0RB0LE_---0LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD0LF_0RE1RD_0LB0RE_---0RG_0LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2463_22 : ~halts (TM_from_str "1RB0LD_0LB1LC_0LD1LC_1RE0LE_0RF0LG_1LA0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1RC_0RD1RC_1LE0RE_0LF0RG_1RA0LC_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2463_23 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0LA_0RE1LC_1LF1RE_---0LG_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1RC_1RD0RA_0LE1RC_1RF1LE_---0RG_1LC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2463_24 : ~halts (TM_from_str "1RB0LD_0LB1RC_1RD---_1LE0RF_1RG0LF_0RG0LE_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1LC_1LD---_1RE0LF_1LG0RF_0LG0RE_1RE1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
