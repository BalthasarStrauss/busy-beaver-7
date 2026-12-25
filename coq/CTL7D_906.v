(* CTL7D_906.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 906) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_906_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RA_1LA1LE_1LF0LF_0LD1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LA_1RA1RE_1RF0RF_0RD1RG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_906_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD0LF_0RA1LE_0LC1LA_---1LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RD0RF_0LA1RE_0RC1RA_---1RG_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_906_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LF_0LC0LB_0RA---_0RG0LB_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RF_0RC0RB_0LA---_0LG0RB_0RC0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_906_03 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0LB_0RC0LA_1RF---_1RG0RC_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD0RB_0LC0RA_1LF---_1LG0LC_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_906_04 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0LB_1RE0LE_1RC1LD_1RA0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0RB_1LE0RE_1LC1RD_1LA0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_906_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RC_0LC0LE_0RB1LG_0RA0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LC_0RC0RE_0LB1RG_0LA0LE_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_906_06 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RE_1RE1LD_1RF1LA_---1LC_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LE_1LE1RD_1LF1RA_---1RC_1LB0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_906_07 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RF_1RE0LA_1RB0LB_1RE1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LF_1LE0RA_1LB0RB_1LE1LE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_906_08 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LD1RE_0LB1LA_1RG0RF_0RD0RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_1RD1LE_0RB1RA_1LG0LF_0LD0LC_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_906_09 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RF_1LA1LE_0LC0LA_1RD1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RB0LF_1RA1RE_0RC0RA_1LD1LG_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_906_10 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RE_1LA1LE_0RA1RF_1RG1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LE_1RA1RE_0LA1LF_1LG1RG_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_906_11 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RE_1RA0LA_0RF1RG_0LD0RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LE_1LA0RA_0LF1LG_0RD0LC_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_906_12 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RE_1RA0LA_0RF1RG_0LD0RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LE_1LA0RA_0LF1LG_0RD0LC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_906_13 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_1RE0LA_0LF---_0RG0RE_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LF_1LE0RA_0RF---_0LG0LE_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_906_14 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_1RE0LA_1RB0LB_1RE0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LF_1LE0RA_1LB0RB_1LE0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_906_15 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA1RA_---1RE_1LF0LG_0LA1LE_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_0RA1LA_---1LE_1RF0RG_0RA1RE_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_906_16 : ~halts (TM_from_str "1RB0LD_1RC1RE_0RD---_1LA0LB_1LF0RG_---1LD_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_0LD---_1RA0RB_1RF0LG_---1RD_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_906_17 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LB_1LC0LD_0RB0RF_0LE0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RB_1RC0RD_0LB0LF_0RE0LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_906_18 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LF_1LA0LE_1LD1LD_0RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RF_1RA0RE_1RD1RD_0LA1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_906_19 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD1LC_0RE0LC_1LA1RE_0RG1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD1RC_0LE0RC_1RA1LE_0LG1LA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_906_20 : ~halts (TM_from_str "1RB0LD_1RC1RG_1RD---_0LE1LA_1RC0RF_1LD1RA_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1LD---_0RE1RA_1LC0LF_1RD1LA_0LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_906_21 : ~halts (TM_from_str "1RB0LE_0LB1LC_1RD1RF_1LE0RC_1RD1LA_---0RG_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1RC_1LD1LF_1RE0LC_1LD1RA_---0LG_1LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_906_22 : ~halts (TM_from_str "1RB0LE_0LC---_1RC1LD_0LE1LD_1RF0LF_0RG1LA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1LC1RD_0RE1RD_1LF0RF_0LG1RA_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_906_23 : ~halts (TM_from_str "1RB0LE_0LC0RC_0RD1LA_1LE1LA_1LF0LG_1LA1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_0LD1RA_1RE1RA_1RF0RG_1RA1RF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_906_24 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RF1LD_0RA0LA_1LC0RA_1RE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_1LF1RD_0LA0RA_1RC0LA_1LE0LG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
