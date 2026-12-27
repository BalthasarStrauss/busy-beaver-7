(* CTL7D_5147.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5147) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5147_00 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD1RF_1LE0LG_0RB1LA_0RA---_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_1RD1LF_1RE0RG_0LB1RA_0LA---_1RA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5147_01 : ~halts (TM_from_str "1RB0LC_1LC---_0RD0RA_0LE1LE_0RF0LD_1RG1LG_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_0LD0LA_0RE1RE_0LF0RD_1LG1RG_1RD1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5147_02 : ~halts (TM_from_str "1RB0LC_1LC1LE_0LD0LB_1RA0RF_1LG0RF_1LD0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RE_0RD0RB_1LA0LF_1RG0LF_1RD0LD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5147_03 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LG1RD_---0RE_1LF0RA_0LB0LA_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RG1LD_---0LE_1RF0LA_0RB0RA_0RA1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5147_04 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RA_1RE1LE_1RF0LD_0LA0RG_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LA_1LE1RE_1LF0RD_0RA0LG_0RB0LE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5147_05 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0LB_1RE0LD_1LA0RF_1RG---_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0RB_1LE0RD_1RA0LF_1LG---_0LD1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5147_06 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LD_1RF1RE_0LC1LE_---0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1RD_1LF1LE_0RC1RE_---0LG_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5147_07 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LE_1RF1RC_---0LD_1LA0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1RE_1LF1LC_---0RD_1RA0LG_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5147_08 : ~halts (TM_from_str "1RB0LD_0RC0LB_1RD---_1RE1LA_1LD1RF_1RB0RG_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1LD---_1LE1RA_1RD1LF_1LB0LG_1LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5147_09 : ~halts (TM_from_str "1RB0LD_0RC0LG_1RD0RB_1LE1LB_0LA0LF_0RD0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_1LD0LB_1RE1RB_0RA0RF_0LD0RE_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5147_10 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0LG_0LE0LC_1LA0RC_0RA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0RG_0RE0RC_1RA0LC_0LA0RE_1LF---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5147_11 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1LG_1LE0LD_1LA1LC_---0RG_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1RG_1RE0RD_1RA1RC_---0LG_1LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5147_12 : ~halts (TM_from_str "1RB0LD_1LC---_0RG0RA_0RE0LG_1RF1LF_1LG1RC_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_0LG0LA_0LE0RG_1LF1RF_1RG1LC_0RD1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5147_13 : ~halts (TM_from_str "1RB0LD_1LC0LB_0LD0LC_0RE1LB_1RE0RF_1RA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RB_0RD0RC_0LE1RB_1LE0LF_1LA1LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5147_14 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LF1LD_1LE---_0LC0LF_1RG0RF_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RF1RD_1RE---_0RC0RF_1LG0LF_1RG0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5147_15 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LE1LD_1RE1LB_0RF1LA_---1RG_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1RE1RD_1LE1RB_0LF1RA_---1LG_1RC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5147_16 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RA_0RB1LE_1LF---_0LC1LA_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LA_0LB1RE_1RF---_0RC1RA_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5147_17 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1RC_1LF0RE_1RD1RC_0LA0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1LC_1RF0LE_1LD1LC_0RA0RB_1RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5147_18 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD0RA_0RF0LE_0RF1LF_1LG---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RD0LA_0LF0RE_0LF1RF_1RG---_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5147_19 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LD0RG_1LE1LD_1LA0LE_1RB1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_0RD0LG_1RE1RD_1RA0RE_1LB1RA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5147_20 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0LF_1LC0LE_1LA0LG_1RA0RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0RF_1RC0RE_1RA0RG_1LA0LF_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5147_21 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RA_---1LE_0LF0LG_1RB0LF_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LA_---1RE_0RF0RG_1LB0RF_1LE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5147_22 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD---_0LE1LA_0RB0LG_0LB1RG_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD---_0RE1RA_0LB0RG_0RB1LG_1LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5147_23 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RA_0LF0LE_0LB1LA_1LA1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1LA_0RF0RE_0RB1RA_1RA1LF_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5147_24 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RA_1LF0LE_0LB1LA_0RC0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1LA_1RF0RE_0RB1RA_0LC0RD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
