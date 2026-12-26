(* CTL7D_1166.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1166) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1166_00 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1RE_1LA0LF_0LG0LB_---0RA_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1LD1LE_1RA0RF_0RG0RB_---0LA_0RC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1166_01 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD1RE_0LE1LD_1LF0RF_1RG0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_0LD1LE_0RE1RD_1RF0LF_1LG0RA_---1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1166_02 : ~halts (TM_from_str "1RB1LA_1RC1RE_0LD1LC_0RA0LC_1RF0RG_1RB---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_0RD1RC_0LA0RC_1LF0LG_1LB---_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1166_03 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RA_0LF1LB_0RC0LE_0LB1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD0LA_0RF1RB_0LC0RE_0RB1RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1166_04 : ~halts (TM_from_str "1RB1LB_0LC0LB_0RE1LD_1RA0LA_1RF0LE_0RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RB_0LE1RD_1LA0RA_1LF0RE_0LG---_1RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1166_05 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD0RE_0LA---_1RF0LD_1RA1LB_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RG_1RD0LE_0RA---_1LF0RD_1LA1RB_0RF1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1166_06 : ~halts (TM_from_str "1RB1LB_0RC1RD_1LA1LG_0RE0RA_1LF---_1LC0LC_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LD_1RA1RG_0LE0LA_1RF---_1RC0RC_1LB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1166_07 : ~halts (TM_from_str "1RB1LB_1LC0LA_0LE0LD_1LC1LG_1LF---_1RG1RF_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_0RE0RD_1RC1RG_1RF---_1LG1LF_1LB0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1166_08 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RF0LD_1LE0LA_1RB---_1RC0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1LF0RD_1RE0RA_1LB---_1LC0LG_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1166_09 : ~halts (TM_from_str "1RB1LB_1LC0RE_0RC1LD_1RA0LA_---1RF_1LG1RA_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_0LC1RD_1LA0RA_---1LF_1RG1LA_0RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1166_10 : ~halts (TM_from_str "1RB1LB_1LC0RF_0RD0LC_0LB1RE_1RD0RG_1RA1RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LF_0LD0RC_0RB1LE_1LD0LG_1LA1LB_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1166_11 : ~halts (TM_from_str "1RB1LB_1LC1RD_1LE0RB_0RB0RC_1LG0LF_0LA---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LD_1RE0LB_0LB0LC_1RG0RF_0RA---_1LD0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1166_12 : ~halts (TM_from_str "1RB1LB_1LC1RF_1LF0LD_1LE1LD_1LA0RB_1RB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LF_1RF0RD_1RE1RD_1RA0LB_1LB0RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1166_13 : ~halts (TM_from_str "1RB1LB_1LC1RG_0LD0LC_1RE1RB_0RD1RF_1LA---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LG_0RD0RC_1LE1LB_0LD1LF_1RA---_1LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1166_14 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LD0RD_1RA0LE_1LG0LF_1RA0LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RD0LD_1LA0RE_1RG0RF_1LA0RB_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1166_15 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LF_1RE---_1LA0RF_1RG0RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD1RF_1LE---_1RA0LF_1LG0LG_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1166_16 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD1RG_1RE0LD_1LB0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_1RD1LG_1LE0RD_1RB0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1166_17 : ~halts (TM_from_str "1RB1LB_1RC0RE_1LD0LB_1RA1LD_1RG0LF_1LE1LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LE_1RD0RB_1LA1RD_1LG0RF_1RE1RC_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1166_18 : ~halts (TM_from_str "1RB1LB_1RC1LD_1RD0RF_1RE0LA_1RF0LG_1LA1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RD_1LD0LF_1LE0RA_1LF0RG_1RA1LF_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1166_19 : ~halts (TM_from_str "1RB1LB_1RC1RF_1LD0RF_1LE0LE_0LA0LD_0RG0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LF_1RD0LF_1RE0RE_0RA0RD_0LG0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1166_20 : ~halts (TM_from_str "1RB1LB_1RC1RF_1RD0RF_1RE0LG_1LF---_1RA0LA_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LF_1LD0LF_1LE0RG_1RF---_1LA0RA_0RD1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1166_21 : ~halts (TM_from_str "1RB1LC_0LA0RD_0LD1LC_1RE0LE_1RF1LG_1LA0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_0RD1RC_1LE0RE_1LF1RG_1RA0RB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1166_22 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1LF_1LA0LD_1LA1RE_0LG0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD1RF_1RA0RD_1RA1LE_0RG0RA_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1166_23 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1RE_1RB1RE_---1RG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1LE_1LB1LE_---1LG_0LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1166_24 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RG0LE_1RF1RE_0RB0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LG0RE_1LF1LE_0LB0RE_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
