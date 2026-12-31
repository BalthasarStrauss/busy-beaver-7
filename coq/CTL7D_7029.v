(* CTL7D_7029.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7029) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7029_00 : ~halts (TM_from_str "1RB1LA_0LC0RF_1LE1RD_1RE---_1RC0LA_0LG1RF_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LF_1RE1LD_1LE---_1LC0RA_0RG1LF_1LA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7029_01 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD1RF_1LD1LE_1RC1LB_1RB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RD1LF_1RD1RE_1LC1RB_1LB1LF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7029_02 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD1RF_1LE1LB_1RF1LD_1RB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RD1LF_1RE1RB_1LF1RD_1LB1LF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7029_03 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA---_0RE1RD_0RF0LC_1LF1LG_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0RA---_0LE1LD_0LF0RC_1RF1RG_1LD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7029_04 : ~halts (TM_from_str "1RB1LA_1RC0LE_0RD0RC_1LE1RD_1RF0LA_1LA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_0LD0LC_1RE1LD_1LF0RA_1RA1LG_0LE---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7029_05 : ~halts (TM_from_str "1RB1LA_1RC0LE_0RD0RC_1LE1RD_1RF0LA_1LB0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_0LD0LC_1RE1LD_1LF0RA_1RB0LG_0LE---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7029_06 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RG_0RA0LA_0LF1RE_1LB0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LG_0LA0RA_0RF1LE_1RB0RB_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7029_07 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_0RF1LE_---1LD_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_0LF1RE_---1RD_0LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7029_08 : ~halts (TM_from_str "1RB1LB_0RC1LB_0LD0RE_0LA0LC_1LF1RE_1LG0LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RB_0RD0LE_0RA0RC_1RF1LE_1RG0RB_1RD---") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7029_09 : ~halts (TM_from_str "1RB1LB_1LC0LD_---0LD_1LE0RF_1RF0LE_1LG0RD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RD_---0RD_1RE0LF_1LF0RE_1RG0LD_1LA0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7029_10 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD1RG_0LD1LE_1RF0LB_---0LA_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD1LG_0RD1RE_1LF0RB_---0RA_0LG0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7029_11 : ~halts (TM_from_str "1RB1LD_1LC---_1LD1RC_1LG1LE_1LA0RF_1RE1RE_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1RD1LC_1RG1RE_1RA0LF_1LE1LE_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7029_12 : ~halts (TM_from_str "1RB1LD_1RC0LG_0RD0LG_0LE0RE_1LA0LF_1LD---_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_0LD0RG_0RE0LE_1RA0RF_1RD---_1LB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7029_13 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA0LE_1LG1LE_0RF1LC_1RB0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_0RA0RE_1RG1RE_0LF1RC_1LB0LB_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7029_14 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RA0LD_1LB1LG_0LF1RE_---0RG_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LA0RD_1RB1RG_0RF1LE_---0LG_0LC0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7029_15 : ~halts (TM_from_str "1RB1LE_1LC1RE_1RB0LD_1LC1LD_0RF1RG_---1RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LE_1LB0RD_1RC1RD_0LF1LG_---1LG_0LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7029_16 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1RG_0LG0RE_0LC0RF_1LE1RB_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD1LG_0RG0LE_0RC0LF_1RE1LB_0RA1LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7029_17 : ~halts (TM_from_str "1RB1LF_0RC1RE_1RD---_1RE0LE_1LD0LF_1LE0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_1LD---_1LE0RE_1RD0RF_1RE0LG_1LF1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7029_18 : ~halts (TM_from_str "1RB1LF_1LC1LB_0RD0LB_0RA1RE_1RD0RF_0RG0LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_0LD0RB_0LA1LE_1LD0LF_0LG0RC_---0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7029_19 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD1RA_1RE0RB_1LC0LF_1RC0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RG_0LD1LA_1LE0LB_1RC0RF_1LC0RE_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7029_20 : ~halts (TM_from_str "1RB1LF_1RC1RF_0RD---_1LE0RB_1LA1LD_0LG0RB_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_0LD---_1RE0LB_1RA1RD_0RG0LB_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7029_21 : ~halts (TM_from_str "1RB1LF_1RC1RF_0RD0LD_1LE1LG_1LA1LD_0LC0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_0LD0RD_1RE1RG_1RA1RD_0RC0LB_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7029_22 : ~halts (TM_from_str "1RB1LG_0LC1RF_0LE1RD_1LC0RD_0RE1LA_0LC1LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LF_0RE1LD_1RC0LD_0LE1RA_0RC1RF_0RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7029_23 : ~halts (TM_from_str "1RB1RA_0RC0RB_1LD0RG_0LE0RC_1LF1LE_0RA1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LB_1RD0LG_0RE0LC_1RF1RE_0LA1LD_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7029_24 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA0RD_0LG1LE_1RE0RF_---0RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA0LD_0RG1RE_1LE0LF_---0LG_0LB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
