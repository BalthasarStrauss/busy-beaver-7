(* CTL7D_2217.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2217) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2217_00 : ~halts (TM_from_str "1RB0LA_1LC0RC_0RE0LD_1LA1LD_1RG0RF_1RA1LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_0LE0RD_1RA1RD_1LG0LF_1LA1RA_---1LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2217_01 : ~halts (TM_from_str "1RB0LA_1LC0RD_---0LD_0LE0LB_1RF1LF_0RA0LG_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_---0RD_0RE0RB_1LF1RF_0LA0RG_1RF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2217_02 : ~halts (TM_from_str "1RB0LA_1LC0RD_---0LD_0LE0LB_1RF1LF_0RA0LG_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_---0RD_0RE0RB_1LF1RF_0LA0RG_1LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2217_03 : ~halts (TM_from_str "1RB0LA_1LC0RD_---0LD_1RE0LG_1RF1RF_1LA0RF_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_---0RD_1LE0RG_1LF1LF_1RA0LF_1LD1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2217_04 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RA0LD_1RE0LE_0RB0LF_1LA1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_0LA0RD_1LE0RE_0LB0RF_1RA1RG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2217_05 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LF0LD_1LE1LG_0RB1LA_1LG---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RF0RD_1RE1RG_0LB1RA_1RG---_1LE0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2217_06 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RG1LD_1RB0LE_1RD1RF_1RA0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1LG1RD_1LB0RE_1LD1LF_1LA0LC_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2217_07 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LG1LD_1LE0LC_0LF1LE_1RA0RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0RG1RD_1RE0RC_0RF1RE_1LA0LE_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2217_08 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RA1LD_0LE1LG_1LF1LB_1RB0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1LA1RD_0RE1RG_1RF1RB_1LB0LC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2217_09 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RD0LC_1RE---_0RF1RB_0LF1LA_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_1LD0RC_1LE---_0LF1LB_0RF1RA_0RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2217_10 : ~halts (TM_from_str "1RB0LA_1LC1RA_0LD0LC_0LE0LC_1RE0RF_0RG0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_0RD0RC_0RE0RC_1LE0LF_0LG0LD_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2217_11 : ~halts (TM_from_str "1RB0LA_1LC1RD_---1LA_0RG1RE_1LF0RA_0LG0RB_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_---1RA_0LG1LE_1RF0LA_0RG0LB_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2217_12 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RE1LA_1RB1RC_0RF1RG_1LD0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0LE1RA_1LB1LC_0LF1LG_1RD0LC_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2217_13 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE1LA_1RA0RB_---0RF_0RG1RE_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE1RA_1LA0LB_---0LF_0LG1LE_1RG1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2217_14 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LD0LC_1LA1LG_1RB0RF_1RA---_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1RD0RC_1RA1RG_1LB0LF_1LA---_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2217_15 : ~halts (TM_from_str "1RB0LA_1RC---_0LD1RD_1RE1LD_1LA0RF_1LB1RG_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0RD1LD_1LE1RD_1RA0LF_1RB1LG_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2217_16 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RF_0LA0LE_1RF1LD_1RG0LE_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD0LF_0RA0RE_1LF1RD_1LG0RE_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2217_17 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RB_1LG1LE_0RA1LF_1LE0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LB_1RG1RE_0LA1RF_1RE0RD_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2217_18 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RG_0LA0LE_1RD0LF_0RC0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LG_0RA0RE_1LD0RF_0LC0LG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2217_19 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LC0RD_1RF0LE_1LA1RG_1RE1RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1RC0LD_1LF0RE_1RA1LG_1LE1LC_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2217_20 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LD1RE_0RG1LC_0RA1LF_1LB0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1RD1LE_0LG1RC_0LA1RF_1RB0LB_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2217_21 : ~halts (TM_from_str "1RB0LA_1RC0RE_1LD0RF_1RG1LE_---0LA_1RG1LB_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_1RD0LF_1LG1RE_---0RA_1LG1RB_0LC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2217_22 : ~halts (TM_from_str "1RB0LA_1RC0RE_1LD1LE_1LF0RC_0RF1RG_0LA0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_1RD1RE_1RF0LC_0LF1LG_0RA0RD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2217_23 : ~halts (TM_from_str "1RB0LA_1RC0RF_0RD0RA_1LE1RE_0LE1LA_1RA1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0LD0LA_1RE1LE_0RE1RA_1LA1LG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2217_24 : ~halts (TM_from_str "1RB0LA_1RC0RG_0LD0RE_1LE1LD_0LF1RA_0RA1LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_0RD0LE_1RE1RD_0RF1LA_0LA1RB_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
