(* CTL7D_5157.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5157) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5157_00 : ~halts (TM_from_str "1RB1RA_0LC1RG_1LF0LD_0RE1LC_0LC0RC_1RA1RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LG_1RF0RD_0LE1RC_0RC0LC_1LA1LD_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5157_01 : ~halts (TM_from_str "1RB1RA_1LC0LE_1RB1LD_1LE1LF_1RA1LG_0LC0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_1LB1RD_1RE1RF_1LA1RG_0RC0RC_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5157_02 : ~halts (TM_from_str "1RB1RA_1LC0LE_1RB1LD_1LE1LF_1RA1LG_0LC0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_1LB1RD_1RE1RF_1LA1RG_0RC0LD_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5157_03 : ~halts (TM_from_str "1RB1RA_1LC1RD_0LD1LD_0RE0LC_0LG1LF_1LE0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_0RD1RD_0LE0RC_0RG1RF_1RE0LA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5157_04 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LG0RD_1LF0LE_1LD1LF_0RA1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1RG0LD_1RF0RE_1RD1RF_0LA1RC_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5157_05 : ~halts (TM_from_str "1RB1RA_1RC0RF_0LD0RG_0LF1LE_0LD1LE_1RA1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_0RD0LG_0RF1RE_0RD1RE_1LA1LB_---1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5157_06 : ~halts (TM_from_str "1RB1RB_1RC1LG_1RD0RC_0LE1LD_1LB1LF_0RA1LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1RG_1LD0LC_0RE1RD_1RB1RF_0LA1RE_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5157_07 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD1RA_1RE0LF_1LA0LA_1LF1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_1RD1LA_1LE0RF_1RA0RA_1RF1RE_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5157_08 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD1RA_---0LE_1LF1LG_0LA0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD1LA_---0RE_1RF1RG_0RA0RF_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5157_09 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LB0LD_1LE1LG_1RB1LF_0LA0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0RB0RD_1RE1RG_1LB1RF_0RA0LA_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5157_10 : ~halts (TM_from_str "1RB1RD_0RC0RA_0RD---_1LD0LE_1LA0LF_1RB1LG_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LA_0LD---_1RD0RE_1RA0RF_1LB1RG_1RA1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5157_11 : ~halts (TM_from_str "1RB1RD_0RC1RE_1RD0LD_1LE0RC_1RG0LF_1LC1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LE_1LD0RD_1RE0LC_1LG0RF_1RC1LF_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5157_12 : ~halts (TM_from_str "1RB1RD_1LC0LE_---0RA_1RE1RC_1RF1LG_0LE1RE_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_---0LA_1LE1LC_1LF1RG_0RE1LE_1LC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5157_13 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA1LB_0RE1RA_1RF0RB_0RG1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA1RB_0LE1LA_1LF0LB_0LG1RC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5157_14 : ~halts (TM_from_str "1RB1RD_1LC1RE_0LD1LC_0RA1LB_---0RF_1RA0LG_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_0RD1RC_0LA1RB_---0LF_1LA0RG_1RF1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5157_15 : ~halts (TM_from_str "1RB1RD_1LC1RE_1LA0LD_1LE0RB_0RA0RF_0RG0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1RA0RD_1RE0LB_0LA0LF_0LG0RG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5157_16 : ~halts (TM_from_str "1RB1RD_1RC1LC_0LA1LE_1LC0RF_0LD1LA_---0LG_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RC_0RA1RE_1RC0LF_0RD1RA_---0RG_0LG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5157_17 : ~halts (TM_from_str "1RB1RD_1RC1LG_1LD0LA_0RA1LE_1RB0LF_0LD0LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RG_1RD0RA_0LA1RE_1LB0RF_0RD0RE_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5157_18 : ~halts (TM_from_str "1RB1RE_0RC---_1RD0RF_1LE0RA_1LF0LF_0LG0RG_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1LD0LF_1RE0LA_1RF0RF_0RG0LG_0RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5157_19 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1LB_0RA0LD_0LD1RF_---1RG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1RD1RB_0LA0RD_0RD1LF_---1LG_0LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5157_20 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1LB_0RA0LD_0RC1RF_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1RD1RB_0LA0RD_0LC1LF_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5157_21 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RE1LD_0LB1RB_---0RF_0RG1RA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1LE1RD_0RB1LB_---0LF_0LG1LA_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5157_22 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LF0LD_1RE0LG_1LF1RE_1RG0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RF0RD_1LE0RG_1RF1LE_1LG0RB_1RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5157_23 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RE0LD_1LB1LF_1LD0RB_1LG---_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1LE0RD_1RB1RF_1RD0LB_1RG---_1RD1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5157_24 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LG_0RD1RF_0RC---_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RG_0LD1LF_0LC---_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
