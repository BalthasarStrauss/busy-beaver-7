(* CTL7D_2334.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2334) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2334_00 : ~halts (TM_from_str "1RB1LC_1RC---_0LD0RE_1RD0RE_1LF1RA_1LG0LG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_0RD0LE_1LD0LE_1RF1LA_1RG0RG_0RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2334_01 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0LG_1LE1LD_1RF0LC_0RA0RG_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1RD0RG_1RE1RD_1LF0RC_0LA0LG_1LF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2334_02 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LD1LE_1LA1RD_0LF0LA_---0LG_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_1RD1RE_1RA1LD_0RF0RA_---0RG_0LD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2334_03 : ~halts (TM_from_str "1RB1LC_1RC1LD_1LD1RE_1LA1RD_0RG1LF_0LB0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RD_1RD1LE_1RA1LD_0LG1RF_0RB0RA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2334_04 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0LF_1LE0RG_0LB---_0LA1LD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_0LD0RF_1RE0LG_0RB---_0RA1RD_1LA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2334_05 : ~halts (TM_from_str "1RB1LD_0LB0RC_1LD1LE_1LA0LC_1LF0RD_---0RG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB0LC_1RD1RE_1RA0RC_1RF0LD_---0LG_0RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2334_06 : ~halts (TM_from_str "1RB1LD_0LC---_1LD0LD_1RE0LC_1RF0RG_1LA0LE_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_1RD0RD_1LE0RC_1LF0LG_1RA0RE_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2334_07 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_0RB0LE_0LG0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_0LB0RE_0RG0RA_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2334_08 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LD1RC_0RF0LE_1LB1LG_0RA1RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RD1LC_0LF0RE_1RB1RG_0LA1LD_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2334_09 : ~halts (TM_from_str "1RB1LD_0LC0RF_1RD1LC_---0LE_1LC1LF_1RG1LA_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_1LD1RC_---0RE_1RC1RF_1LG1RA_1RE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2334_10 : ~halts (TM_from_str "1RB1LD_0LC1LE_1LA0LD_0RC0RF_---0LF_1RG0LG_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RE_1RA0RD_0LC0LF_---0RF_1LG0RG_1LC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2334_11 : ~halts (TM_from_str "1RB1LD_0RC0RE_0LD1LE_1LE0LG_1RF1LC_---1RA_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_0RD1RE_1RE0RG_1LF1RC_---1LA_1RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2334_12 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD0LA_0RB1LE_1RF1RG_0LD1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RD0RA_0LB1RE_1LF1LG_0RD1RF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2334_13 : ~halts (TM_from_str "1RB1LD_0RC1RA_0LD0RA_0LE0LF_1RD1LE_---1LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LA_0RD0LA_0RE0RF_1LD1RE_---1RG_1LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2334_14 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LA0RF_1RE0LD_1RC0RG_1RB1LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LD_1RA0LF_1LE0RD_1LC0LG_1LB1RE_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2334_15 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LC1RA_0RD0LA_1LA0RF_---1RG_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RC1LA_0LD0RA_1RA0LF_---1LG_0RB1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2334_16 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LC1RD_1LA0LA_---0RF_1RG0RC_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RC1LD_1RA0RA_---0LF_1LG0LC_1LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2334_17 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD0RD_1LA0LF_0RC0RF_1RG1LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD0LD_1RA0RF_0LC0LF_1LG1RA_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2334_18 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LC0LA_1LE0LA_1RF1LD_0RG0RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RC0RA_1RE0RA_1LF1RD_0LG0LB_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2334_19 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD0RB_1LE1LG_1RA0LE_0RC1RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RD0LB_1RE1RG_1LA0RE_0LC1LE_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2334_20 : ~halts (TM_from_str "1RB1LD_1LC---_1LG0LD_1LE0RF_1LF0LB_1RD1RC_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1RG0RD_1RE0LF_1RF0RB_1LD1LC_0LA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2334_21 : ~halts (TM_from_str "1RB1LD_1LC0LG_1RD0LB_1RE0RC_0LF1LA_---1RA_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RG_1LD0RB_1LE0LC_0RF1RA_---1LA_1RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2334_22 : ~halts (TM_from_str "1RB1LD_1LC0RA_1RD1LB_0LC1RE_0RG1RF_0RD1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_1LD1RB_0RC1LE_0LG1LF_0LD1LF_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2334_23 : ~halts (TM_from_str "1RB1LD_1LC0RC_0RF0RA_0LE1LD_1RA0LD_1RG---_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_0LF0LA_0RE1RD_1LA0RD_1LG---_1RE0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2334_24 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RA_1LF0RB_1RC1LG_1RB---_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA1LA_1RF0LB_1LC1RG_1LB---_1LE0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
