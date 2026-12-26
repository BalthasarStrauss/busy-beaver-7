(* CTL7D_1486.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1486) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1486_00 : ~halts (TM_from_str "1RB1RC_1LC1RD_1LG1RD_0RB1LE_---0LF_1RD0LD_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LD_1RG1LD_0LB1RE_---0RF_1LD0RD_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1486_01 : ~halts (TM_from_str "1RB1RC_1LC1RD_1LG1RD_0RB1LE_---0LF_1RD0LD_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LD_1RG1LD_0LB1RE_---0RF_1LD0RD_1LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1486_02 : ~halts (TM_from_str "1RB1RC_1LC1RD_1RG1LD_0RB1LE_---0LF_1RD0LD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LD_1LG1RD_0LB1RE_---0RF_1LD0RD_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1486_03 : ~halts (TM_from_str "1RB1RC_1LC1RE_---1LD_1LA0LD_1LB1RF_1RG1LB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_---1RD_1RA0RD_1RB1LF_1LG1RB_0LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1486_04 : ~halts (TM_from_str "1RB1RC_1LC1RE_---1LD_1LA0LD_1LE1LF_1RG1RF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_---1RD_1RA0RD_1RE1RF_1LG1LF_0LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1486_05 : ~halts (TM_from_str "1RB1RC_1LC1RE_---1LD_1LA0LD_1LE1RF_1RG1LB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_---1RD_1RA0RD_1RE1LF_1LG1RB_0LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1486_06 : ~halts (TM_from_str "1RB1RC_1LC1RE_---1LD_1LA0LD_1RF0LB_1RG0LB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_---1RD_1RA0RD_1LF0RB_1LG0RB_0LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1486_07 : ~halts (TM_from_str "1RB1RC_1LC1RE_---1LD_1LA0LD_1RF0LB_1RG1LB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_---1RD_1RA0RD_1LF0RB_1LG1RB_0LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1486_08 : ~halts (TM_from_str "1RB1RC_1LC1RE_---1LD_1LA0LD_1RF1LF_1RG1RF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_---1RD_1RA0RD_1LF1RF_1LG1LF_0LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1486_09 : ~halts (TM_from_str "1RB1RC_1LC1RE_0RG1LD_1LE0LF_0RF0RA_0LB1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_0LG1RD_1RE0RF_0LF0LA_0RB1LA_---1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1486_10 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LA1LD_1LC0LC_1RB0RF_1RG1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1RA1RD_1RC0RC_1LB0LF_1LG1LB_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1486_11 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LD0LB_0RA1LF_0RC0RG_0LG---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1RD0RB_0LA1RF_0LC0LG_0RG---_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1486_12 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LD0LB_1RA1LC_0LF1RG_0RD0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1RD0RB_1LA1RC_0RF1LG_0LD0LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1486_13 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LD0LB_1RA1LC_0LF1RG_1RD0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1RD0RB_1LA1RC_0RF1LG_1LD0LD_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1486_14 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LD0LC_0RB0LG_1RF0RB_1LF0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1RD0RC_0LB0RG_1LF0LB_1RF0LE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1486_15 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LD1RA_1LA0LD_1LF0RG_0LC0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1RD1LA_1RA0RD_1RF0LG_0RC0RF_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1486_16 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LD1RC_1RA1LB_0RG1LF_1LD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1RD1LC_1LA1RB_0LG1RF_1RD0RD_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1486_17 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LF0LD_1RE0LE_0RB0LG_1LE0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1RF0RD_1LE0RE_0LB0RG_1RE0RA_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1486_18 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LF0LD_1RE0LE_0RB1LG_1LE0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1RF0RD_1LE0RE_0LB1RG_1RE0RA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1486_19 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RA0LD_1LA0LB_0RA0LF_---1LG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1LA0RD_1RA0RB_0LA0RF_---1RG_1RE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1486_20 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RB0LD_1RA0LC_0RF1RG_1RA1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1LB0RD_1LA0RC_0LF1LG_1LA1LB_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1486_21 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RB0LD_1RC0LC_0RF0RG_1RA1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1LB0RD_1LC0RC_0LF0LG_1LA1LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1486_22 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RB0LD_1RC0LC_0RF1RG_1RA1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1LB0RD_1LC0RC_0LF1LG_1LA1LB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1486_23 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RB0LD_1RC0LC_0RF1RG_1RA1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1LB0RD_1LC0RC_0LF1LG_1LA1LB_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1486_24 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RD0LB_1LF1RA_0RA---_1RD0LG_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1LD0RB_1RF1LA_0LA---_1LD0RG_1RC0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
