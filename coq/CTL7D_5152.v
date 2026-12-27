(* CTL7D_5152.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5152) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5152_00 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LE1LD_0RE1LC_1RF0LB_0RA1RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RE1RD_0LE1RC_1LF0RB_0LA1LF_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5152_01 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0RA_0LA0LE_0LG0RF_0LC---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0LA_0RA0RE_0RG0LF_0RC---_0RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5152_02 : ~halts (TM_from_str "1RB0RF_0LC0RE_0LD1LC_0RA0LF_1RA1LA_1RD0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LE_0RD1RC_0LA0RF_1LA1RA_1LD0LG_0RB---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5152_03 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LD1RC_0RE0LD_1LB1RF_1RA0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LG_1RD1LC_0LE0RD_1RB1LF_1LA0LE_0LF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5152_04 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1RA_1LE0RA_1LF1LE_1RG0LF_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD1LA_1RE0LA_1RF1RE_1LG0RF_1LC0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5152_05 : ~halts (TM_from_str "1RB0RF_0RC1LD_0LD---_1RE1LF_0LB1RG_1LD0LB_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RD_0RD---_1LE1RF_0RB1LG_1RD0RB_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5152_06 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD1LE_0RE---_0RB1LF_1LE0LG_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD1RE_0LE---_0LB1RF_1RE0RG_0RC0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5152_07 : ~halts (TM_from_str "1RB0RF_1LC0LC_1LF1LD_1RC1LE_0LB1RB_1RG0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1RF1RD_1LC1RE_0RB1LB_1LG0LD_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5152_08 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RA0LD_1RE0LE_1LB1RG_1LA1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_0LA0RD_1LE0RE_1RB1LG_1RA1RD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5152_09 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LA1LD_1RE0LF_1LD0RA_1RD0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0RA1RD_1LE0RF_1RD0LA_1LD0RC_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5152_10 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD1LD_0RE0LC_1RB1LB_0RG0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD1RD_0LE0RC_1LB1RB_0LG0RD_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5152_11 : ~halts (TM_from_str "1RB0RF_1LC1RD_---0RD_1LE0LD_0LF1LD_1RG0LF_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_---0LD_1RE0RD_0RF1RD_1LG0RF_0LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5152_12 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RB0LD_1LC0LG_1RA0LD_1RA---_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0LB0RD_1RC0RG_1LA0RD_1LA---_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5152_13 : ~halts (TM_from_str "1RB0RF_1RC---_1RD1LD_1LE0RE_1RG0LF_1LD1LE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1LD1RD_1RE0LE_1LG0RF_1RD1RE_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5152_14 : ~halts (TM_from_str "1RB0RF_1RC0RA_0LD0RG_1LE1LD_1RB1LF_1RD0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_0RD0LG_1RE1RD_1LB1RF_1LD0RD_---0RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5152_15 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0RA_0LA0LE_0LA1LD_0LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0LA_0RA0RE_0RA1RD_0RD0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5152_16 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD1RA_0LE1RG_0LA0LG_1LD---_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_0LD1LA_0RE1LG_0RA0RG_1RD---_1RB0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5152_17 : ~halts (TM_from_str "1RB0RF_1RC1LA_1LD0RB_1LE0LD_0RB0LC_---1RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RA_1RD0LB_1RE0RD_0LB0RC_---1LG_0LD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5152_18 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD0LE_1LE1RD_1RA1LC_1RD0RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LF_1RD0RE_1RE1LD_1LA1RC_1LD0LG_---1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5152_19 : ~halts (TM_from_str "1RB0RG_0RC---_1RD1RA_1LE1LF_1RC1LF_0LG1LF_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD1LA_1RE1RF_1LC1RF_0RG1RF_0LE0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5152_20 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD0LE_0LC0RA_0LF---_0LA1LG_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1LD0RE_0RC0LA_0RF---_0RA1RG_1RC1RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5152_21 : ~halts (TM_from_str "1RB0RG_0RC1LG_1LD1LF_0LD1LE_0LF0LE_1RA---_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RG_1RD1RF_0RD1RE_0RF0RE_1LA---_0LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5152_22 : ~halts (TM_from_str "1RB0RG_0RC1RC_1LC1RD_1RE1LD_1RF0LE_0RA0RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LC_1RC1LD_1LE1RD_1LF0RE_0LA0LB_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5152_23 : ~halts (TM_from_str "1RB0RG_1LC0LB_0RD1LA_0RF1LE_1LD---_1RG1LF_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_0LD1RA_0LF1RE_1RD---_1LG1RF_1RB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5152_24 : ~halts (TM_from_str "1RB0RG_1LC0LC_0RD1LB_0LA1RE_---1RF_1RC0RA_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_0LD1RB_0RA1LE_---1LF_1LC0LA_0LC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
