(* CTL7D_159.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 159) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_159_00 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LD0RA_1RA1LE_0LG1LB_0LE1RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RD0LA_1LA1RE_0RG1RB_0RE1LC_---0RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_159_01 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RA_1RB1LE_0LD0LD_---1LG_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RD0LA_1LB1RE_0RD0RD_---1RG_0RB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_159_02 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RA_1RB1LE_1RD0LD_---1LG_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RD0LA_1LB1RE_1LD0RD_---1RG_0RB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_159_03 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD1LC_1LE0RA_0LB0LD_1LE0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RD1RC_1RE0LA_0RB0RD_1RE0LG_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_159_04 : ~halts (TM_from_str "1RB1RD_1RC0LG_1RD---_1LE0RG_0RF0LF_1RA1RD_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1LD---_1RE0LG_0LF0RF_1LA1LD_1LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_159_05 : ~halts (TM_from_str "1RB1RD_1RC0LG_1RD0RA_0LD0RE_1RF---_1LB0LD_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1LD0LA_0RD0LE_1LF---_1RB0RD_0RF1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_159_06 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA0LD_0LE1LC_0LA1RF_0RE0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_1RA0RD_0RE1RC_0RA1LF_0LE0LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_159_07 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA0LD_0LE1LC_0LA1RF_0RG---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_1RA0RD_0RE1RC_0RA1LF_0LG---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_159_08 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA0LD_0RG1LE_---0LF_0LG1LC_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_1RA0RD_0LG1RE_---0RF_0RG1RC_0RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_159_09 : ~halts (TM_from_str "1RB1RD_1RC0RD_1RD1LA_1LE1RA_1LE0LF_1RC1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LD_1LD1RA_1RE1LA_1RE0RF_1LC1RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_159_10 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LD_0LE1LC_0LA1RF_0RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RD_0RE1RC_0RA1LF_0LE1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_159_11 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LD_0LF1LC_---1LD_0LA1RG_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RD_0RF1RC_---1RD_0RA1LG_0LF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_159_12 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LD_0LF1LC_---1RD_0LA1RG_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RD_0RF1RC_---1LD_0RA1LG_0LF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_159_13 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LD_0LF1LC_---1RF_0LA1RG_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RD_0RF1RC_---1LF_0RA1LG_0LF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_159_14 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LD_0LF1LC_0LA1RF_0LA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RD_0RF1RC_0RA1LF_0RA0LG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_159_15 : ~halts (TM_from_str "1RB1RD_1RC0RG_0RD0LC_1LE---_1RF0LA_1RG1RE_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_0LD0RC_1RE---_1LF0RA_1LG1LE_0RE1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_159_16 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD---_0LE1LD_0LF0LC_1RG1LE_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD---_0RE1RD_0RF0RC_1LG1RE_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_159_17 : ~halts (TM_from_str "1RB1RD_1RC0RG_1RD0LF_0RE1LF_1LC1RA_1LA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1LD0RF_0LE1RF_1RC1LA_1RA0RC_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_159_18 : ~halts (TM_from_str "1RB1RD_1RC0RG_1RD0LF_0RE1LF_1LC1RG_1LA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1LD0RF_0LE1RF_1RC1LG_1RA0RC_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_159_19 : ~halts (TM_from_str "1RB1RD_1RC1LB_0RD1LF_1RE0LB_1LC0RA_1LG1LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_0LD1RF_1LE0RB_1RC0LA_1RG1RC_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_159_20 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LD---_1RG0LE_1LF0LB_0RA1LD_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RE_1RD---_1LG0RE_1RF0RB_0LA1RD_0LF0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_159_21 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LD---_1RG0LE_1LF0LB_0RA1LD_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RE_1RD---_1LG0RE_1RF0RB_0LA1RD_0LF1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_159_22 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LD1LB_0RF0RC_1LD0LC_---1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RE_1RD1RB_0LF0LC_1RD0RC_---1LG_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_159_23 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LA0LD_0LE1LC_0LA1RF_0RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_1RA0RD_0RE1RC_0RA1LF_0LE1LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_159_24 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LA0LD_0LE1LC_0LA1RF_0RG---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_1RA0RD_0RE1RC_0RA1LF_0LG---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
