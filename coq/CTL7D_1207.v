(* CTL7D_1207.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1207) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1207_00 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RB_1LA1RD_0LD1LG_0RA0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1LB_1RA1LD_0RD1RG_0LA0LE_0RA---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1207_01 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RE_0LA1LB_0RF1LG_1LA1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RD1LE_0RA1RB_0LF1RG_1RA1LE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1207_02 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD0LA_1LB1RF_0RD1LA_0RB1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LE_1RD0RA_1RB1LF_0LD1RA_0LB1LG_---1LC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1207_03 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1LE_0LE1LD_1RF0LC_0RA0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1RD1RE_0RE1RD_1LF0RC_0LA0RB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1207_04 : ~halts (TM_from_str "1RB0LE_1LC---_0RF0LD_1LE0LA_0LB1LD_1LD1RG_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_0LF0RD_1RE0RA_0RB1RD_1RD1LG_0LF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1207_05 : ~halts (TM_from_str "1RB0LE_1LC---_1LG0LD_0RE0RE_1RF0LF_1RC1LA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RG0RD_0LE0LE_1LF0RF_1LC1RA_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1207_06 : ~halts (TM_from_str "1RB0LE_1LC0LC_1RD1RC_1LA0RF_1LC0LA_1RB0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RC_1LD1LC_1RA0LF_1RC0RA_1LB0LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1207_07 : ~halts (TM_from_str "1RB0LE_1LC0LF_1RD0LB_1RA1RE_0RC1RG_1LB1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_1LD0RB_1LA1LE_0LC1LG_1RB1RB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1207_08 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LA0LD_0LB1LG_1RF---_1RG---_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RA0RD_0RB1RG_1LF---_1LG---_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1207_09 : ~halts (TM_from_str "1RB0LE_1LC0RC_---0RD_0LE1LD_1RF0LF_1RG1LA_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_---0LD_0RE1RD_1LF0RF_1LG1RA_1RD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1207_10 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LC_1RB1LD_1LC1LF_0LG0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RC_1LB1RD_1RC1RF_0RG0LF_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1207_11 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RG0LD_1RA0LC_0RF1RG_0LC1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1LG0RD_1LA0RC_0LF1LG_0RC1LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1207_12 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD1LB_1RA1LG_1RF1LA_0RA0LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD1RB_1LA1RG_1LF1RA_0LA0RB_0RB---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1207_13 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1RD_1RG1RC_1LA0LA_1RB---_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RE1LD_1LG1LC_1RA0RA_1LB---_0LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1207_14 : ~halts (TM_from_str "1RB0LE_1LC1LF_0LD1LB_1RE0LG_0RA---_1LC0RG_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_0RD1RB_1LE0RG_0LA---_1RC0LG_0RA0LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1207_15 : ~halts (TM_from_str "1RB0LE_1LC1LF_1RG1RD_0RB1LA_1RF0LD_0RC---_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_1LG1LD_0LB1RA_1LF0RD_0LC---_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1207_16 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RD0LC_1LE0RB_---1RF_0RA1LG_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1LD0RC_1RE0LB_---1LF_0LA1RG_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1207_17 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA1LC_0RE1RB_1RF0LF_0LG0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA1RC_0LE1LB_1LF0RF_0RG0LB_---0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1207_18 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RF1LD_1LE0RD_1LA0LB_0RG1LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0LF1RD_1RE0LD_1RA0RB_0LG1RE_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1207_19 : ~halts (TM_from_str "1RB0LE_1LC1RG_0RB0LD_0RE0LG_1LD1LF_1LA---_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_0LB0RD_0LE0RG_1RD1RF_1RA---_1RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1207_20 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0RG_1LE1RC_0LF1LE_0RB0LD_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0LD0LG_1RE1LC_0RF1RE_0LB0RD_1RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1207_21 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RF_1LG1RE_1RF0LF_0RC1LA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LF_1RG1LE_1LF0RF_0LC1RA_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1207_22 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RG_1RF0LA_0LD1LG_1RD0RA_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LG_1LF0RA_0RD1RG_1LD0LA_1LD0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1207_23 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0LG_0RE0RC_1LF0RB_0LA0LE_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0RG_0LE0LC_1RF0LB_0RA0RE_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1207_24 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RG_1LE1LE_1LF0LD_0LA0RD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LG_1RE1RE_1RF0RD_0RA0LD_1LA0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
