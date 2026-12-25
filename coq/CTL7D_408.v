(* CTL7D_408.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 408) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_408_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_1RG1RE_1LF0RA_0LC1RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_1LG1LE_1RF0LA_0RC1LF_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_408_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LD1LA_0LF1RE_0RB0LE_0RA1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RD1RA_0RF1LE_0LB0RE_0LA1RG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_408_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LD1LA_1RA1RE_1LE0LC_1LG1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RD1RA_1LA1LE_1RE0RC_1RG1LB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_408_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LD1LC_1RE0LC_---1RA_0RA1RG_0RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RD1RC_1LE0RC_---1LA_0LA1LG_0LG1LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_408_04 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE1LD_0RB1LA_1LA---_1LG0LD_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE1RD_0LB1RA_1RA---_1RG0RD_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_408_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LF0LD_1LE1RF_1LC1LG_1LA0RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RF0RD_1RE1LF_1RC1RG_1RA0LB_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_408_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LF1LA_---1RE_1RA1RG_0LA0RF_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RF1RA_---1LE_1LA1LG_0RA0LF_0LC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_408_07 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD1RC_0LE1LD_1RF1RE_0RB1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LD1LC_0RE1RD_1LF1LE_0LB1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_408_08 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD1RC_1LE1RB_---0RF_0LC1LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LD1LC_1RE1LB_---0LF_0RC1RG_1RA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_408_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RF0LD_1LE0RA_0LB1LA_1RD1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LF0RD_1RE0LA_0RB1RA_1LD1RG_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_408_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_---1LD_1LA1RB_1RG0RA_1LA0LB_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---1RD_1RA1LB_1LG0LA_1RA0RB_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_408_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_---1LD_1LA1RD_0RC0RA_1LD1LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---1RD_1RA1LD_0LC0LA_1RD1RG_0RA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_408_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_---1LD_1LA1RD_0RC0RA_1LD1LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---1RD_1RA1LD_0LC0LA_1RD1RG_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_408_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_---1LD_1LA1RD_0RC0RA_1LD1LG_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---1RD_1RA1LD_0LC0LA_1RD1RG_1RF1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_408_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_---1LD_1LA1RD_0RC0RA_1LD1LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---1RD_1RA1LD_0LC0LA_1RD1RG_1RF1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_408_15 : ~halts (TM_from_str "1RB0LF_1LC0RE_---1LD_1LA1RD_0RC0RA_1LD1LG_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---1RD_1RA1LD_0LC0LA_1RD1RG_1LF1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_408_16 : ~halts (TM_from_str "1RB0LF_1LC0RE_---1LD_1LA1RD_0RC0RA_1LE1LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---1RD_1RA1LD_0LC0LA_1RE1RG_0RA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_408_17 : ~halts (TM_from_str "1RB0LF_1LC0RE_---1LD_1LA1RD_0RC0RA_1LE1LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---1RD_1RA1LD_0LC0LA_1RE1RG_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_408_18 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA0LD_1LE0LG_1RB1RF_0RB0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RA0RD_1RE0RG_1LB1LF_0LB0RF_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_408_19 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA0LD_1LE1LG_1RB1RF_0RB0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RA0RD_1RE1RG_1LB1LF_0LB0RA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_408_20 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA0LD_1LE1LG_1RB1RF_0RB0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RA0RD_1RE1RG_1LB1LF_0LB0RA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_408_21 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA0LD_1LE1LG_1RB1RF_0RB0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RA0RD_1RE1RG_1LB1LF_0LB0RF_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_408_22 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LD0LB_1LA0LG_1RF0LB_0RB0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RD0RB_1RA0RG_1LF0RB_0LB0LE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_408_23 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LD1LB_1LA1LF_0RA1RF_1RE1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RD1RB_1RA1RF_0LA1LF_1LE1RG_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_408_24 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LD1LC_0LE1LC_1RF1RE_1LG0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RD1RC_0RE1RC_1LF1LE_1RG0LD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
