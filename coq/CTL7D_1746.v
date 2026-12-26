(* CTL7D_1746.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1746) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1746_00 : ~halts (TM_from_str "1RB0LC_0RC1RG_0LD1LA_1RE0RF_1RC---_1LC1RA_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_0RD1RA_1LE0LF_1LC---_1RC1LA_0LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1746_01 : ~halts (TM_from_str "1RB0LC_1LA0LF_1LD1LB_0RE0LG_0LA1RF_1RE1RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RF_1RD1RB_0LE0RG_0RA1LF_1LE1LD_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1746_02 : ~halts (TM_from_str "1RB0LC_1LA0RA_1RD1LF_1RE---_1RG1RB_1LC0LA_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LA_1LD1RF_1LE---_1LG1LB_1RC0RA_0RB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1746_03 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD0LA_1RE---_1RF0LB_1LC1RG_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_1LD0RA_1LE---_1LF0RB_1RC1LG_0LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1746_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LF_0RE0RA_1LB0LG_1LD0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RF_0LE0LA_1RB0RG_1RD0RG_1RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1746_05 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD0LA_0RE1RF_1RA0LC_0RA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LC_1LD0RA_0LE1LF_1LA0RC_0LA0LG_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1746_06 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LF_0RE---_0RG1RB_0LA0LG_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RF_0LE---_0LG1LB_0RA0RG_0LF1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1746_07 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0LF_0RB0LC_1RF1RG_1RA1LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD0RF_0LB0RC_1LF1LG_1LA1RC_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1746_08 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LA_1LC1LB_0RF0LF_0RG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RA_1RC1RB_0LF0RF_0LG0LA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1746_09 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD1LA_1RE1RF_0RA1RD_0RC0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1RD1RA_1LE1LF_0LA1LD_0LC0RA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1746_10 : ~halts (TM_from_str "1RB0LC_1LC0LG_0LD0LC_0RE1LF_1RE0RA_0LB0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RG_0RD0RC_0LE1RF_1LE0LA_0RB0LD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1746_11 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LF1LA_1RA0LE_1LD1LG_---1LA_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_0RF1RA_1LA0RE_1RD1RG_---1RA_0RE1RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1746_12 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LD0RB_1RE1LA_1RF1RG_0RB---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RD0LB_1LE1RA_1LF1LG_0LB---_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1746_13 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RD0LB_0RA1LE_1RD0LF_1RC1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1LD0RB_0LA1RE_1LD0RF_1LC1RG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1746_14 : ~halts (TM_from_str "1RB0LC_1LC0RE_---1RD_1LG1LB_1RA0LF_1LE0LD_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_---1LD_1RG1RB_1LA0RF_1RE0RD_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1746_15 : ~halts (TM_from_str "1RB0LC_1LC1LD_1LA0LB_1LA1RE_---1RF_0RA1RG_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RD_1RA0RB_1RA1LE_---1LF_0LA1LG_0RE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1746_16 : ~halts (TM_from_str "1RB0LC_1LC1LF_1RD1LB_0RE0RA_1RA1RD_0LB1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RF_1LD1RB_0LE0LA_1LA1LD_0RB1RG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1746_17 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LF1LD_1RE1LA_1RF0RD_0RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0RF1RD_1LE1RA_1LF0LD_0LG0RD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1746_18 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LE0RD_0LF0RB_1LA0LD_0LG---_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1RE0LD_0RF0LB_1RA0RD_0RG---_0RE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1746_19 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LF1LD_1LA0LE_---1RD_0LG0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1RF1RD_1RA0RE_---1LD_0RG0RF_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1746_20 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA0LB_0RB1RE_0RB1RF_1RG0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RA0RB_0LB1LE_0LB1LF_1LG0LC_---0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1746_21 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RB1LA_1RE0RB_1RB0LF_1LE1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1LB1RA_1LE0LB_1LB0RF_1RE1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1746_22 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA0LD_1LC1LA_1RG1RF_0RC---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RA0RD_1RC1RA_1LG1LF_0LC---_1LA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1746_23 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LD1LC_1LA1RD_---1LF_0RG0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RD1RC_1RA1LD_---1RF_0LG0LG_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1746_24 : ~halts (TM_from_str "1RB0LC_1LC1RG_0RA1LD_1LE0LA_1LF0LG_0LC---_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_0LA1RD_1RE0RA_1RF0RG_0RC---_0LF1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
