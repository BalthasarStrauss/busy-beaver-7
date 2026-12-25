(* CTL7D_1046.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1046) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1046_00 : ~halts (TM_from_str "1RB1LD_1RC0LD_0LA0RF_1LB1LE_0RA---_1RG0RC_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_0RA0LF_1RB1RE_0LA---_1LG0LC_0RG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1046_01 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LA---_1RE0LB_0RA1LF_0RG1RF_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1RA---_1LE0RB_0LA1RF_0LG1LF_1LE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1046_02 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LA1LF_1RF0LE_0LD1LD_0RG0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1RA1RF_1LF0RE_0RD1RD_0LG0LA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1046_03 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LA1LF_1RF0LE_0LD1LD_0RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1RA1RF_1LF0RE_0RD1RD_0LG0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1046_04 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LA1RF_1LG1LE_1LF0RE_0LA0RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1RA1LF_1RG1RE_1RF0LE_0RA0LB_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1046_05 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LB1LA_0LE1LC_1RE0RF_1RG0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1RB1RA_0RE1RC_1LE0LF_1LG0LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1046_06 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LD0RG_0LE1LB_1RF0RC_1RA---_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1RD0LG_0RE1RB_1LF0LC_1LA---_1LE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1046_07 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LD1RE_1LB0LA_1RG1RF_0RB---_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1RD1LE_1RB0RA_1LG1LF_0LB---_1RG0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1046_08 : ~halts (TM_from_str "1RB1LD_1RC0LD_1RD1RB_1RE1LF_1LA0RG_0RB1LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1LD1LB_1LE1RF_1RA0LG_0LB1RA_---0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1046_09 : ~halts (TM_from_str "1RB1LD_1RC0LD_1RD1RB_1RE1LF_1LA0RG_1LD1LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1LD1LB_1LE1RF_1RA0LG_1RD1RA_---0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1046_10 : ~halts (TM_from_str "1RB1LD_1RC0LD_1RD1RB_1RE1LF_1LA0RG_1RF1LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1LD1LB_1LE1RF_1RA0LG_1LF1RA_---0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1046_11 : ~halts (TM_from_str "1RB1LD_1RC0LD_1RD1RE_1LB0LA_1RF1RE_0RC1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1LD1LE_1RB0RA_1LF1LE_0LC1LG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1046_12 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LA1RF_0RG1LA_0LD1LB_0LF0RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_0RA1LF_0LG1RA_0RD1RB_0RF0LC_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1046_13 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LD---_0LE0RE_1RF0LF_1RG1LB_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_0RD---_0RE0LE_1LF0RF_1LG1RB_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1046_14 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD0RF_1RE1LG_1LA1LB_0RB0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_0LD0LF_1LE1RG_1RA1RB_0LB0LC_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1046_15 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA---_0RB0RE_1RF1LE_1RG0LF_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA---_0LB0LE_1LF1RE_1LG0RF_1RB1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1046_16 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0LA_---0LC_1RE1RF_1LB1RG_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0RA_---0RC_1LE1LF_1RB1LG_1LC1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1046_17 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RB_1LE0LB_1LB1RF_1LA1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LB_1RE0RB_1RB1LF_1RA1LG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1046_18 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA1RF_0LE1LA_1LB1LD_1RG0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA1LF_0RE1RA_1RB1RD_1LG0RG_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1046_19 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD0RC_0RB0LA_1RA1LF_0LG0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RD0LC_0LB0RA_1LA1RF_0RG0RB_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1046_20 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RA_0LE1LC_1RF1LE_---0RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD0LA_0RE1RC_1LF1RE_---0LG_0LE1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1046_21 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RA_0LE1LD_1RF1LE_---0RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD0LA_0RE1RD_1LF1RE_---0LG_0LE1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1046_22 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RB_1LB0RA_1LB0LF_1LG0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD0LB_1RB0LA_1RB0RF_1RG0LA_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1046_23 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD1RF_1LB1LF_1LD0LC_1LA0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD1LF_1RB1RF_1RD0RC_1RA0RG_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1046_24 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD1RG_1LB0LA_---1LF_1LB1RB_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD1LG_1RB0RA_---1RF_1RB1LB_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
