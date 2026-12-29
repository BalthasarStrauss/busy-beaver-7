(* CTL7D_6534.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6534) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6534_00 : ~halts (TM_from_str "1RB0RE_1RC0LG_0LD1RF_0LE1LD_0RB0LD_1RE0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_0RD1LF_0RE1RD_0LB0RD_1LE0LA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6534_01 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LG1RD_1RE---_0RF1RG_1LC0LA_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RF_0RG1LD_1LE---_0LF1LG_1RC0RA_0LD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6534_02 : ~halts (TM_from_str "1RB0RF_0LC1LE_0RD1LC_0RE1LB_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RE_0LD1RC_0LE1RB_0LF1LE_1LG1LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6534_03 : ~halts (TM_from_str "1RB0RF_1LC---_0LD1LC_1RE0LA_1RF1RA_0LG1RG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RD1RC_1LE0RA_1LF1LA_0RG1LG_0LD0RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6534_04 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RA0RD_0LB0LE_1LD1RG_1RE1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0LA0LD_0RB0RE_1RD1LG_1LE1RD_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6534_05 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RF1LD_1LE0LD_1LC0LA_0RE1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1LF1RD_1RE0RD_1RC0RA_0LE1LA_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6534_06 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD0LB_1LA0LB_0RF0RA_1RD0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_0RD0RB_1RA0RB_0LF0LA_1LD0LA_---0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6534_07 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LB0LF_1RF0LE_1LD0LF_1LD1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RB0RF_1LF0RE_1RD0RF_1RD1RA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6534_08 : ~halts (TM_from_str "1RB0RG_1RC1RA_1RD0LC_0RE1RE_1LE0LF_1RG0LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1LD0RC_0LE1LE_1RE0RF_1LG0RB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6534_09 : ~halts (TM_from_str "1RB1LA_0RC0LE_1LD1RF_0LA1LE_1RG1LD_1RB1RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1RD1LF_0RA1RE_1LG1RD_1LB1LC_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6534_10 : ~halts (TM_from_str "1RB1LA_1RC0RF_0RD0LF_1LE1RE_1RA---_1RB1LG_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_0LD0RF_1RE1LE_1LA---_1LB1RG_0RF0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6534_11 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0RA_1LE---_1LF1RE_1LB0LF_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1LD0LA_1RE---_1RF1LE_1RB0RF_1LA0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6534_12 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0RA_1RE---_1LE0LF_1LB0LF_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1LD0LA_1LE---_1RE0RF_1RB0RF_1LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6534_13 : ~halts (TM_from_str "1RB1LB_0LC1RF_1RE0LD_1LC1LD_1LA1RE_---0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LF_1LE0RD_1RC1RD_1RA1LE_---0LG_0LD1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6534_14 : ~halts (TM_from_str "1RB1LB_1LC0LD_---0LD_1LE0RF_1RF0LE_1LG0RD_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RD_---0RD_1RE0LF_1LF0RE_1RG0LD_0LG0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6534_15 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD1LB_0LE1LA_1LA---_0RD0RG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LF_1RD1RB_0RE1RA_1RA---_0LD0LG_0LB0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6534_16 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LD1LB_0RE0LA_0RF1RG_1RC1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_0RD1RB_0LE0RA_0LF1LG_1LC1LD_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6534_17 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD1LB_0LF0RE_0LC0RA_1RA0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD1RB_0RF0LE_0RC0LA_1LA0RG_---1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6534_18 : ~halts (TM_from_str "1RB1LC_1RC0RB_0LD0RA_1LG1LE_0LF0RD_1LA0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LB_0RD0LA_1RG1RE_0RF0LD_1RA0RB_---1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6534_19 : ~halts (TM_from_str "1RB1LD_0RC1RF_1RD0RD_0LE1RC_0RA1LE_1RB0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1LD0LD_0RE1LC_0LA1RE_1LB0LG_---0RF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6534_20 : ~halts (TM_from_str "1RB1LD_1LC0LG_1RE0RA_1LB0RF_0LC1RA_---1RE_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RG_1LE0LA_1RB0LF_0RC1LA_---1LE_1RF1RB") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6534_21 : ~halts (TM_from_str "1RB1LD_1RC---_1RD1RE_1LC0LF_0RG0LA_1LC0RB_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1LD1LE_1RC0RF_0LG0RA_1RC0LB_1RD0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6534_22 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LD1RG_1LA0LA_1LF1RE_0LD1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RD1LG_1RA0RA_1RF1LE_0RD1LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6534_23 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD---_1RE0LB_1LA0RE_0RB1LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1LD---_1LE0RB_1RA0LE_0LB1RG_0RA0RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6534_24 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0RB_1RE0RC_1RF---_1LA0LA_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD0LB_1LE0LC_1LF---_1RA0RA_1LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
