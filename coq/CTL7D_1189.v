(* CTL7D_1189.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1189) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1189_00 : ~halts (TM_from_str "1RB1LF_0RC1LF_1RD0LD_0RE1LG_1LA0RF_0LC1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RF_1LD0RD_0LE1RG_1RA0LF_0RC1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1189_01 : ~halts (TM_from_str "1RB1LF_0RC1LF_1RD0LD_1RE1LG_1LA0LF_0LC0RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RF_1LD0RD_1LE1RG_1RA0RF_0RC0LC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1189_02 : ~halts (TM_from_str "1RB1LF_0RC1LG_0RD0LB_1RE1LD_1LA1LG_1RD1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RG_0LD0RB_1LE1RD_1RA1RG_1LD1LC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1189_03 : ~halts (TM_from_str "1RB1LF_0RC1LG_0RD0RG_1LD1RE_---0LA_1LG1LA_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RG_0LD0LG_1RD1LE_---0RA_1RG1RA_1LA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1189_04 : ~halts (TM_from_str "1RB1LF_0RC1LG_0RD1RG_1RE---_1LA0RG_0LF0LE_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RG_0LD1LG_1LE---_1RA0LG_0RF0RE_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1189_05 : ~halts (TM_from_str "1RB1LF_0RC1LG_1LD0RF_1LE0LE_0LA0LD_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RG_1RD0LF_1RE0RE_0RA0RD_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1189_06 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD0LD_1RE1LG_1LA0LF_1RB0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RG_1LD0RD_1LE1RG_1RA0RF_1LB0LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1189_07 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LD0RA_0LE0LA_1RB1LE_0LA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LA_1RD0LA_0RE0RA_1LB1RE_0RA0RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1189_08 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LD0RA_0LE0RA_1RB1LE_0LA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LA_1RD0LA_0RE0LA_1LB1RE_0RA0RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1189_09 : ~halts (TM_from_str "1RB1LF_0RC1RA_1RD0LA_1RE1RA_1LA1LG_---0LC_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LA_1LD0RA_1LE1LA_1RA1RG_---0RC_1RD1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1189_10 : ~halts (TM_from_str "1RB1LF_0RC1RA_1RD0LE_1LC0RG_0LA---_1LC0LA_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LA_1LD0RE_1RC0LG_0RA---_1RC0RA_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1189_11 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD0RA_1LE0LG_0RB1LA_0LD1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD0LA_1RE0RG_0LB1RA_0RD1RA_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1189_12 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD0RG_1RE1LF_---1RF_1LA0LA_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD0LG_1LE1RF_---1LF_1RA0RA_0LD1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1189_13 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD1RB_0LD1RE_1LA1LE_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD1LB_0RD1LE_1RA1RE_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1189_14 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD1RB_0RD1LE_1LA1LE_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD1LB_0LD1RE_1RA1RE_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1189_15 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD1RC_0RE0RG_1LA1LE_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD1LC_0LE0LG_1RA1RE_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1189_16 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD1RF_1LE0LB_1RF0LD_1RG0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD1LF_1RE0RB_1LF0RD_1LG0LA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1189_17 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD---_1RE0LG_1LF0RG_1RE1LA_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD---_1LE0RG_1RF0LG_1LE1RA_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1189_18 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD0LF_0LE1RG_1LA1LE_0LE1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD0RF_0RE1LG_1RA1RE_0RE1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1189_19 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD1RG_1LE0LB_1LA1LE_0LE0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD1LG_1RE0RB_1RA1RE_0RE0RD_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1189_20 : ~halts (TM_from_str "1RB1LF_0RC1RC_0LD0LA_0RE1RD_1LC0RB_1LG0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LC_0RD0RA_0LE1LD_1RC0LB_1RG0RA_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1189_21 : ~halts (TM_from_str "1RB1LF_0RC1RC_0LD0LA_0RE1RD_1LC0RB_1LG1LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LC_0RD0RA_0LE1LD_1RC0LB_1RG1RB_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1189_22 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD0LE_1LE0LE_0LG0RA_1LD---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LC_1LD0RE_1RE0RE_0RG0LA_1RD---_0RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1189_23 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD0RB_1LE0LA_0LA0RF_1LD1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LC_1LD0LB_1RE0RA_0RA0LF_1RD1RG_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1189_24 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD0RB_1LE0LA_0LA1LF_1LD1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LC_1LD0LB_1RE0RA_0RA1RF_1RD1RG_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
