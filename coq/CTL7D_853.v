(* CTL7D_853.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 853) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_853_00 : ~halts (TM_from_str "1RB0RC_0RC1LG_1RD0LD_0RE1LG_1LF0LB_1LA---_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RG_1LD0RD_0LE1RG_1RF0RB_1RA---_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_853_01 : ~halts (TM_from_str "1RB0RC_0RC1RG_0RD1LE_0LE1RA_1RD1RF_1LB0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LG_0LD1RE_0RE1LA_1LD1LF_1RB0RC_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_853_02 : ~halts (TM_from_str "1RB0RC_1LA---_1LD1RC_1LE1RA_0LA1LF_0LE0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1RD1LC_1RE1LA_0RA1RF_0RE0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_853_03 : ~halts (TM_from_str "1RB0RC_1LA0RD_1LF0LB_1RE0LE_1RC1LG_1RE1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LD_1RF0RB_1LE0RE_1LC1RG_1LE1RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_853_04 : ~halts (TM_from_str "1RB0RC_1LA0RG_1RF0LD_1RE0LE_1RC0LD_1LD0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LG_1LF0RD_1LE0RE_1LC0RD_1RD0LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_853_05 : ~halts (TM_from_str "1RB0RC_1LA1LE_1RC0RD_1LB1RD_---1LF_1LG0LB_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RE_1LC0LD_1RB1LD_---1RF_1RG0RB_0RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_853_06 : ~halts (TM_from_str "1RB0RC_1LB1LC_1RD0RF_1LG1RE_---1RA_0LA1LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1RC_1LD0LF_1RG1LE_---1LA_0RA1RG_1RF0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_853_07 : ~halts (TM_from_str "1RB0RC_1LC---_1RG0RD_1RA0LE_1LF1LD_1LD0LE_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LG0LD_1LA0RE_1RF1RD_1RD0RE_1RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_853_08 : ~halts (TM_from_str "1RB0RC_1LC0LE_---0RD_0LE1LD_1RF0LF_1RG1LB_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_---0LD_0RE1RD_1LF0RF_1LG1RB_1RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_853_09 : ~halts (TM_from_str "1RB0RC_1LC0LE_1LG1LD_0RB0LC_1LF---_1RA1RG_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1RG1RD_0LB0RC_1RF---_1LA1LG_0LF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_853_10 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_0LE1LF_1LC1LC_1LG1LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_0RE1RF_1RC1RC_1RG1RD_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_853_11 : ~halts (TM_from_str "1RB0RC_1LC0RD_0LD1LB_1RE0LC_0RF---_1LG0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_0RD1RB_1LE0RC_0LF---_1RG0LG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_853_12 : ~halts (TM_from_str "1RB0RC_1LC0RD_1LD0RA_0LE1LD_1RF0LF_0RB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_1RD0LA_0RE1RD_1LF0RF_0LB1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_853_13 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD0LD_1RA0LG_0LE0RF_0RB---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD0RD_1LA0RG_0RE0LF_0LB---_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_853_14 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD1RA_1LE1LE_0LA0LD_0RG1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1RD1LA_1RE1RE_0RA0RD_0LG1LA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_853_15 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LE1RD_0RB0LD_1LD0LA_---1RG_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1RE1LD_0LB0RD_1RD0RA_---1LG_0RG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_853_16 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RA1LD_0LC0LE_0LF0LB_0RC1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LA1RD_0RC0RE_0RF0RB_0LC1RG_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_853_17 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RA0LD_0RE1RF_0LB---_1LF1LG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LA0RD_0LE1LF_0RB---_1RF1RG_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_853_18 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RA1LD_0RE0LC_---0LB_1LC0RG_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LA1RD_0LE0RC_---0RB_1RC0LG_0RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_853_19 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RB0LD_1LE0LE_1RF0LD_0RB0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LB0RD_1RE0RE_1LF0RD_0LB0LE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_853_20 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RD0LC_1LE1LF_0RF0LE_1RA1RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LD0RC_1RE1RF_0LF0RE_1LA1LF_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_853_21 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RG_1LG1LE_1RF0RF_1RA0LC_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD0LG_1RG1RE_1LF0LF_1LA0RC_0RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_853_22 : ~halts (TM_from_str "1RB0RC_1RC0LB_0LD0RD_1LE1LB_1RA0RF_1RG1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RB_0RD0LD_1RE1RB_1LA0LF_1LG1LG_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_853_23 : ~halts (TM_from_str "1RB0RC_1RC0RA_1RD1LA_1LE1RG_1RB0LF_1LE0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LA_1LD1RA_1RE1LG_1LB0RF_1RE0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_853_24 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LB0RE_---0LE_1LF1LB_1LG0RD_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RD_1RB0LE_---0RE_1RF1RB_1RG0LD_1LA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
