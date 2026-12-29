(* CTL7D_6908.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6908) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6908_00 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD1RF_1LE1LB_0RC1LD_1RB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RD1LF_1RE1RB_0LC1RD_1LB1LF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6908_01 : ~halts (TM_from_str "1RB1LA_1LC0LD_---1RD_1RA1RE_1LF1RG_1RC0LA_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RD_---1LD_1LA1LE_1RF1LG_1LC0RA_0RG0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6908_02 : ~halts (TM_from_str "1RB1LA_1RC0LE_0RD0RC_1LE1RD_0RF0LA_1RG1RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_0LD0LC_1RE1LD_0LF0RA_1LG1LF_1RE---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6908_03 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD0LD_1RA0LC_1RA0RF_1LG0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD0RD_1LA0RC_1LA0LF_1RG0LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6908_04 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0LA_1RE1RB_0LF---_0LG1RF_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD0RA_1LE1LB_0RF---_0RG1LF_1LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6908_05 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LD0RF_---0RE_0RA1LF_1LE1RG_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_1RD0LF_---0LE_0LA1RF_1RE1LG_0RG0RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6908_06 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD1RD_0LA1RG_0RF0LE_1LC---_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1LD1LD_0RA1LG_0LF0RE_1RC---_0LD0LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6908_07 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0RC_1LE1RD_1LA0LA_---1RG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD0LC_1RE1LD_1RA0RA_---1LG_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6908_08 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD0LF_0RE0RF_1LF0RG_1LC0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LF_1LD0RF_0LE0LF_1RF0LG_1RC0RA_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6908_09 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0LF_0RE0RF_1LF1RB_1LC0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LG_1LD0RF_0LE0LF_1RF1LB_1RC0RA_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6908_10 : ~halts (TM_from_str "1RB1LB_0RC1RG_1RD0RF_1LE1RA_0LA1LD_0RE1RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LG_1LD0LF_1RE1LA_0RA1RD_0LE1LC_---0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6908_11 : ~halts (TM_from_str "1RB1LB_1LB0LC_0LD1LC_1RE---_1RF0RE_1RG0LA_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RB0RC_0RD1RC_1LE---_1LF0LE_1LG0RA_1RC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6908_12 : ~halts (TM_from_str "1RB1LB_1LC0RC_0RG0LD_0RE1RC_1LF---_1LA0LF_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LC_0LG0RD_0LE1LC_1RF---_1RA0RF_0LD1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6908_13 : ~halts (TM_from_str "1RB1LB_1LC1RD_0LD0LC_0RE0LD_1RF1RG_1LA0RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LD_0RD0RC_0LE0RD_1LF1LG_1RA0LE_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6908_14 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LD0LA_0LE0LD_1RF---_0RF1RG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RB_1RD0RA_0RE0RD_1LF---_0LF1LG_1RA0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6908_15 : ~halts (TM_from_str "1RB1LB_1RC0LF_0LD0LB_1LE1LD_1RF0LC_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_0RD0RB_1RE1RD_1LF0RC_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6908_16 : ~halts (TM_from_str "1RB1LB_1RC1RC_1LD0LG_1LE1LD_1RF0LC_1LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LC_1RD0RG_1RE1RD_1LF0RC_1RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6908_17 : ~halts (TM_from_str "1RB1LC_0LA0LE_1LD0LC_1RB1RG_1LC0RF_1RD---_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RE_1RD0RC_1LB1LG_1RC0LF_1LD---_0LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6908_18 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LD1RG_1RE0LD_0RF1RD_1RC1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RD1LG_1LE0RD_0LF1LD_1LC1LB_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6908_19 : ~halts (TM_from_str "1RB1LC_0LA1LF_1RD---_0RE0RD_1LA1RG_1LB1LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RF_1LD---_0LE0LD_1RA1LG_1RB1RG_1RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6908_20 : ~halts (TM_from_str "1RB1LC_1LA---_1RC0RD_0RE1LE_0LA1RF_1RE1RG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LC0LD_0LE1RE_0RA1LF_1LE1LG_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6908_21 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LE_0RB0LC_1RF1LF_1LD0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RE_0LB0RC_1LF1RF_1RD0LG_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6908_22 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD1LE_0LE0RG_1LF1RF_1LA0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD1RE_0RE0LG_1RF1LF_1RA0RD_0LB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6908_23 : ~halts (TM_from_str "1RB1LC_1LC0LF_1LA0RD_0RG1RE_1LB0RC_0LE1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RF_1RA0LD_0LG1LE_1RB0LC_0RE1LB_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6908_24 : ~halts (TM_from_str "1RB1LC_1RC1RG_0LD0LC_1LE0RD_1LF---_1LA0LB_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LG_0RD0RC_1RE0LD_1RF---_1RA0RB_1RA0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
