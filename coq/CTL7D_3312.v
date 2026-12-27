(* CTL7D_3312.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3312) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3312_00 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RE0LD_0LB1LG_1RF1RG_1LA---_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_1LE0RD_0RB1RG_1LF1LG_1RA---_1RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3312_01 : ~halts (TM_from_str "1RB0RE_0LC1LE_1LD1LC_1RA1RG_---1RF_0LD0RD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RE_1RD1RC_1LA1LG_---1LF_0RD0LD_1LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3312_02 : ~halts (TM_from_str "1RB0RE_0LC1LF_1LG0LD_1RE1LF_1RF1RC_1RA1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RF_1RG0RD_1LE1RF_1LF1LC_1LA1RB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3312_03 : ~halts (TM_from_str "1RB0RE_0RC---_1RD1RF_1LE1LD_1LF0LD_0RG0LC_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1LD1LF_1RE1RD_1RF0RD_0LG0RC_1LA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3312_04 : ~halts (TM_from_str "1RB0RE_0RC0LB_1RD1RA_1LB1LD_---1RF_1RG1RF_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RB_1LD1LA_1RB1RD_---1LF_1LG1LF_0RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3312_05 : ~halts (TM_from_str "1RB0RE_0RC0LC_1RD0RA_1LE0LF_0LA1LC_1LG0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RC_1LD0LA_1RE0RF_0RA1RC_1RG0RD_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3312_06 : ~halts (TM_from_str "1RB0RE_0RC0LD_1RD0LB_0LA1RA_1LF---_1LG1LG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RD_1LD0RB_0RA1LA_1RF---_1RG1RG_0LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3312_07 : ~halts (TM_from_str "1RB0RE_0RC0LD_1RD1RA_1LE1RG_1RA0LF_1LB1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RD_1LD1LA_1RE1LG_1LA0RF_1RB1RD_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3312_08 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LF_1LA0RB_0RB1RF_1LG---_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1LD0RF_1RA0LB_0LB1LF_1RG---_0RD1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3312_09 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD---_1LE0LE_1RF0LD_1RA0RG_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD---_1RE0RE_1LF0RD_1LA0LG_1LF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3312_10 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LB0LD_1LE1LD_1RF1LB_---1RA_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1RB0RD_1RE1RD_1LF1RB_---1LA_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3312_11 : ~halts (TM_from_str "1RB0RE_0RC0RG_1RD1RB_1LE---_1LF0LF_1RG0LA_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1LD1LB_1RE---_1RF0RF_1LG0RA_1RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3312_12 : ~halts (TM_from_str "1RB0RE_0RC1LC_1LD0RD_0LE0LA_1RA0LF_1LE1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RC_1RD0LD_0RE0RA_1LA0RF_1RE1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3312_13 : ~halts (TM_from_str "1RB0RE_0RC1RD_0LD1RF_1LE---_1RA0LF_1LG1RB_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LD_0RD1LF_1RE---_1LA0RF_1RG1LB_0RB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3312_14 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA---_1LE0RF_1RA0LD_1LG0RG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA---_1RE0LF_1LA0RD_1RG0LG_0RE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3312_15 : ~halts (TM_from_str "1RB0RE_1LB1LC_1RD1LE_1LF1LA_---0RF_0LG1LF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB1RC_1LD1RE_1RF1RA_---0LF_0RG1RF_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3312_16 : ~halts (TM_from_str "1RB0RE_1LC---_1LD1LC_1RA0LF_0LB0RC_0RA0LG_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RD1RC_1LA0RF_0RB0LC_0LA0RG_1LG0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3312_17 : ~halts (TM_from_str "1RB0RE_1LC0LA_1LD0LD_1RA0LC_1RF1RG_0LG1RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1RD0RD_1LA0RC_1LF1LG_0RG1LA_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3312_18 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RA0LD_0LB1LF_1RC1RF_1LG0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1LA0RD_0RB1RF_1LC1LF_1RG0LE_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3312_19 : ~halts (TM_from_str "1RB0RE_1LC0LF_0RA0LD_0LB---_1RC1LG_1LB1RG_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_0LA0RD_0RB---_1LC1RG_1RB1LG_0LF0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3312_20 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LE1LD_0LC0RG_0LF0LC_1RA0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RE1RD_0RC0LG_0RF0RC_1LA0RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3312_21 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RA1LD_1RA0LF_1RC1RF_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0LA1RD_1LA0RF_1LC1LF_1LG0RD_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3312_22 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LB1LD_1RA0LF_0LC1RF_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RB1RD_1LA0RF_0RC1LF_1LG0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3312_23 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD0LC_0LE0RG_1RF0LE_1RA0RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD0RC_0RE0LG_1LF0RE_1LA0LF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3312_24 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA0LD_1RA1LD_1RF1LF_1RG0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LA0RD_1LA1RD_1LF1RF_1LG0RC_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
