(* CTL7D_2892.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2892) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2892_00 : ~halts (TM_from_str "1RB0LF_1LC0LF_0RD0LC_1RE1RF_1LA0RE_0LA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RF_0LD0RC_1LE1LF_1RA0LE_0RA1LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2892_01 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD1RC_0RE0RG_1LF---_1LA0LA_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD1LC_0LE0LG_1RF---_1RA0RA_1RB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2892_02 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RE0RD_1RA1RC_1LF1RG_1LA0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0LE0LD_1LA1LC_1RF1LG_1RA0RE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2892_03 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LA1RD_1LC1RE_1RC0RG_1LA0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RA1LD_1RC1LE_1LC0LG_1RA0RA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2892_04 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LG1LD_1LE0RE_0RA1RB_1LA---_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RG1RD_1RE0LE_0LA1LB_1RA---_0RC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2892_05 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RD1LA_1RE1RG_1RA---_1LC0LA_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LD1RA_1LE1LG_1LA---_1RC0RA_1LB1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2892_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LB_1RB1RE_0LE0LB_1LG---_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RB_1LB1LE_0RE0RB_1RG---_0RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2892_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_1RA1LF_1RA0LC_1RG1RE_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_1LA1RF_1LA0RC_1LG1LE_1RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2892_08 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RD1RD_1RB1RE_1LF0RC_1RD0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1LD1LD_1LB1LE_1RF0LC_1LD0RA_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2892_09 : ~halts (TM_from_str "1RB0LF_1LC1RB_1LE1RD_0RA0RB_0LD1LF_0LE1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1RE1LD_0LA0LB_0RD1RF_0RE1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2892_10 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA0LD_1LE0LG_1LA0RE_1LB1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RA0RD_1RE0RG_1RA0LE_1RB1RD_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2892_11 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LF0LD_1LA1LG_0RA0RF_1RE0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RF0RD_1RA1RG_0LA0LF_1LE0RC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2892_12 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RF1RD_1RE1LD_0RB1RE_0LD1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1LF1LD_1LE1RD_0LB1LE_0RD1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2892_13 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD0LE_1RA0LC_0LC1LC_0RD1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1RD0RE_1LA0RC_0RC1RC_0LD1LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2892_14 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD0RB_0LA1LE_0RC1RE_---0LG_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1RD0LB_0RA1RE_0LC1LE_---0RG_1RB1RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2892_15 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD0RB_1LB---_1RA1LF_1LE1LG_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_1LD0LB_1RB---_1LA1RF_1RE1RG_0RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2892_16 : ~halts (TM_from_str "1RB0LF_1RC0LG_1RD0RA_1RE1RC_1LF1LE_---1LG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_1LD0LA_1LE1LC_1RF1RE_---1RG_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2892_17 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_0RA0LE_1LB1LD_1LA0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_0LA0RE_1RB1RD_1RA0RG_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2892_18 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RA_0RE0RG_1LF---_1LA0LA_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LA_0LE0LG_1RF---_1RA0RA_0RA0LC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2892_19 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RB_1RE0RG_1LA0LE_0LE1LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LB_1LE0LG_1RA0RE_0RE1RE_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2892_20 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1RG_1RE1RB_1LF1LF_1LA0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD1LG_1LE1LB_1RF1RF_1RA0RE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2892_21 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0LG_0LE---_1RF1LD_1LA0LC_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD0RG_0RE---_1LF1RD_1RA0RC_0RE0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2892_22 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0RA_1RE1LF_0LD---_1LA0LD_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD0LA_1LE1RF_0RD---_1RA0RD_1RB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2892_23 : ~halts (TM_from_str "1RB0LF_1RC1LE_0LD0RB_0LA0LE_1RA1RF_0LG1LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_0RD0LB_0RA0RE_1LA1LF_0RG1RB_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2892_24 : ~halts (TM_from_str "1RB0LF_1RC1LG_0LD0RE_1LB1LD_1RF1LB_1RC1RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_0RD0LE_1RB1RD_1LF1RB_1LC1LD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
