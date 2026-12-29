(* CTL7D_6309.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6309) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6309_00 : ~halts (TM_from_str "1RB---_0LC0RD_1LD1LA_0LE0RF_1LC0RF_0RG1RF_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_1RD1RA_0RE0LF_1RC0LF_0LG1LF_0LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6309_01 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RG_0LD1RA_1LF1RE_1LF1LC_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LG_0RD1LA_1RF1LE_1RF1RC_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6309_02 : ~halts (TM_from_str "1RB---_0RC0RA_0LD1LA_1RE0LF_0LE1LD_1LG1RG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_0RD1RA_1LE0RF_0RE1RD_1RG1LG_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6309_03 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LE_1RE1LB_1LE0LF_0LA0RG_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RE_1LE1RB_1RE0RF_0RA0LG_0RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6309_04 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0RG_0LD1LE_0LE1RA_1LF0RC_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0LG_0RD1RE_0RE1LA_1RF0LC_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6309_05 : ~halts (TM_from_str "1RB---_0RC1RC_0RD0RC_1LE0RC_0LF0RA_1LG1LB_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_0LD0LC_1RE0LC_0RF0LA_1RG1RB_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6309_06 : ~halts (TM_from_str "1RB---_1LC0LE_0LD0RD_1LE1RD_1RG1LF_0LA1LB_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RD0LD_1RE1LD_1LG1RF_0RA1RB_0LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6309_07 : ~halts (TM_from_str "1RB---_1LC0RB_0LG1LD_0RE1LC_0LF1RE_0RG0RD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0RG1RD_0LE1RC_0RF1LE_0LG0LD_1LA0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6309_08 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LD_0RE0LG_0RB1RE_1LB0LA_0LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RD_0LE0RG_0LB1LE_1RB0RA_0RF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6309_09 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LG0RC_1LF0RG_0LC0RB_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RG0LC_1RF0LG_0RC0LB_1LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6309_10 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_0RB0RC_1LD0LC_1LF1RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE0RD_0LB0LC_1RD0RC_1RF1LG_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6309_11 : ~halts (TM_from_str "1RB0LB_0LC1LD_0RC1RD_1LE1RF_0LG1LF_1LA0RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RD_0LC1LD_1RE1LF_0RG1RF_1RA0LD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6309_12 : ~halts (TM_from_str "1RB0LB_0RC0RB_1RD1LE_1LE1LB_0LG1LF_0LF1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LB_1LD1RE_1RE1RB_0RG1RF_0RF1LA_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6309_13 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE0LF_0RB0LF_1LA0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LA_1RE0RF_0LB0RF_1RA0RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6309_14 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LE_1LE0LG_0RB0LF_1LA---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD1RE_1RE0RG_0LB0RF_1RA---_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6309_15 : ~halts (TM_from_str "1RB0LC_0RC1LF_0RD0RB_1LE---_0LE1RA_0LG0RB_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RF_0LD0LB_1RE---_0RE1LA_0RG0LB_1LE1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6309_16 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0LE_0RF1LE_0RE1LA_1RG1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD0RE_0LF1RE_0LE1RA_1LG1LF_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6309_17 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LC1LD_1LA0LC_0RB1RF_0RB1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_0RC1RD_1RA0RC_0LB1LF_0LB1LG_0LE---") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6309_18 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RD_0LA1LE_0RF1LB_---1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LD_0RA1RE_0LF1RB_---1LG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6309_19 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LC1LD_1LE0RB_1RA1LF_0LA1LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_1RC1RD_1RE0LB_1LA1RF_0RA1RG_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6309_20 : ~halts (TM_from_str "1RB0LF_0RC0LF_0RD0RC_1RE0LG_1LA---_0LF0RA_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RF_0LD0LC_1LE0RG_1RA---_0RF0LA_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6309_21 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1RG_0LD1RA_0RB0RF_1LF0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1LG_0RD1LA_0LB0LF_1RF0LB_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6309_22 : ~halts (TM_from_str "1RB0LF_0RC1RA_0RD---_1LD0LE_1RF0LG_0RA1LF_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_0LD---_1RD0RE_1LF0RG_0LA1RF_0RA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6309_23 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LF0LD_0RA0LC_1RA0RG_1RG1LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RF0RD_0LA0RC_1LA0LG_1LG1RD_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6309_24 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RA0LD_1LA1LE_0LF0RB_0RB---_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LA0RD_1RA1RE_0RF0LB_0LB---_0RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
