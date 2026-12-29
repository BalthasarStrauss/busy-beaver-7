(* CTL7D_6937.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6937) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6937_00 : ~halts (TM_from_str "1RB1RB_1LC0LF_---1RD_1LE1LD_1RF1LG_0RA1RF_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RF_---1LD_1RE1RD_1LF1RG_0LA1LF_0RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6937_01 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1LC_1RE1LF_1LA1RE_0LC0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1RC_1LE1RF_1RA1LE_0RC0RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6937_02 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1LC_1RE1LF_1LA1RE_0LC1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1RC_1LE1RF_1RA1LE_0RC1RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6937_03 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1LC_1RE1LG_---1RF_1LA1RE_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1RC_1LE1RG_---1LF_1RA1LE_0RC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6937_04 : ~halts (TM_from_str "1RB1RB_1RC0LA_1LD1LG_1LE1LD_1RF0LC_1LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RA_1RD1RG_1RE1RD_1LF0RC_1RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6937_05 : ~halts (TM_from_str "1RB1RB_1RC0LD_0RD1LA_0LE0RE_1LF0LG_0RA1LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RD_0LD1RA_0RE0LE_1RF0RG_0LA1RD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6937_06 : ~halts (TM_from_str "1RB1RB_1RC0LF_0LD1LB_1LE1LD_1RF0LC_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_0RD1RB_1RE1RD_1LF0RC_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6937_07 : ~halts (TM_from_str "1RB1RB_1RC0LF_0LD1LB_1LE1LD_1RF0LC_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_0RD1RB_1RE1RD_1LF0RC_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6937_08 : ~halts (TM_from_str "1RB1RC_0LA0LG_1RD0RE_1LD1LA_---0RF_0RD0LG_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RG_1LD0LE_1RD1RA_---0LF_0LD0RG_0RF1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6937_09 : ~halts (TM_from_str "1RB1RC_0LC0RC_0RE1RD_1LE---_0RA0LF_0LG1RE_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LC_0LE1LD_1RE---_0LA0RF_0RG1LE_1RB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6937_10 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RA1RD_1RE---_1LF1RF_0RA0LG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LG_1LA1LD_1LE---_1RF1LF_0LA0RG_1RE0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6937_11 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RA_0RE1LF_0LA1LE_0RC0LG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LA_0LE1RF_0RA1RE_0LC0RG_0LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6937_12 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RA_1RE1LF_0LA1LE_0RC0LG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LA_1LE1RF_0RA1RE_0LC0RG_0LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6937_13 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD1RA_0RE1LG_---1LF_0LA1LE_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RE_1RD1LA_0LE1RG_---1RF_0RA1RE_0LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6937_14 : ~halts (TM_from_str "1RB1RC_0RC0RG_0LD1LE_1LD0LA_1RF0RB_1RB0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_0RD1RE_1RD0RA_1LF0LB_1LB0LE_1LD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6937_15 : ~halts (TM_from_str "1RB1RC_1LA0LA_1RB0RD_0RE1RG_0RF0LF_1LF1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RA_1LB0LD_0LE1LG_0LF0RF_1RF1RC_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6937_16 : ~halts (TM_from_str "1RB1RC_1LA0LA_1RB1RD_1LE0RF_1LE1LC_---0RG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RA_1LB1LD_1RE0LF_1RE1RC_---0LG_0LE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6937_17 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RF0RD_1LC1LE_1LB1LD_---1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LF0LD_1RC1RE_1RB1RD_---1LG_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6937_18 : ~halts (TM_from_str "1RB1RC_1LC0RB_1RA0LD_1LA1LE_0LG1LF_1LD1RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1LA0RD_1RA1RE_0RG1RF_1RD1LC_0RD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6937_19 : ~halts (TM_from_str "1RB1RC_1LC1LD_0RF0RB_1LE1LE_1LC0LB_---1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RD_0LF0LB_1RE1RE_1RC0RB_---1LG_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6937_20 : ~halts (TM_from_str "1RB1RC_1RC0RD_1LD0RE_0LA1LA_---0RF_0RG0LG_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LD_1RD0LE_0RA1RA_---0LF_0LG0RG_1RG1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6937_21 : ~halts (TM_from_str "1RB1RC_1RC1RB_0LD0RG_0RE0RD_0RF0LF_1LF1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_0RD0LG_0LE0LD_0LF0RF_1RF1RA_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6937_22 : ~halts (TM_from_str "1RB1RC_1RC1RC_1LD0LG_1LE1LD_1RF0LC_1LA1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LC_1RD0RG_1RE1RD_1LF0RC_1RA1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6937_23 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RF_1LE0LE_0LD0LA_0RA1RG_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD1LF_1RE0RE_0RD0RA_0LA1LG_0LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6937_24 : ~halts (TM_from_str "1RB1RD_1LB0LC_1RD0LE_0RD1RA_0LE1LF_1LG0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB0RC_1LD0RE_0LD1LA_0RE1RF_1RG0RF_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
