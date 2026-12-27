(* CTL7D_4905.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4905) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4905_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RG_---1LA_1LA0LA_1RB1RG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LG_---1RA_1RA0RA_1LB1LG_0RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4905_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD---_1LA0LE_1LD1LA_1RG0RA_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD---_1RA0RE_1RD1RA_1LG0LA_0RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4905_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD---_1LA1RE_1LD1LA_1RG0RA_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD---_1RA1LE_1RD1RA_1LG0LA_0RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4905_03 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD1RF_1RE0RB_1LA0LF_0LE0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD1LF_1LE0LB_1RA0RF_0RE0LA_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4905_04 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_---1LA_1RF0LA_1RB---_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LA_---1RA_1LF0RA_1LB---_0LF1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4905_05 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RC_1LF1LA_0RF---_1LG1LC_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LC_1RF1RA_0LF---_1RG1RC_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4905_06 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RF_---1LA_1RF0LA_0LD0LG_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LF_---1RA_1LF0RA_0RD0RG_1LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4905_07 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD1RE_---1LA_1RF0LD_1RG1RC_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RB_1RD1LE_---1RA_1LF0RD_1LG1LC_0LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4905_08 : ~halts (TM_from_str "1RB0LE_1RC1LE_0LD1RA_0RA1LD_1RF1LG_1LB0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_0RD1LA_0LA1RD_1LF1RG_1RB0LB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4905_09 : ~halts (TM_from_str "1RB0LE_1RC1LE_0LD1RA_1LE1LD_1RF1LG_---0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_0RD1LA_1RE1RD_1LF1RG_---0LB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4905_10 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0RB_---1LA_1LB1RG_1RD1LC_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_1RD0LB_---1RA_1RB1LG_1LD1RC_1RE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4905_11 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD1RG_0RA1LE_1RF1LD_0LD0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_1RD1LG_0LA1RE_1LF1RD_0RD0LA_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4905_12 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD0RB_0LA1LD_1RF1LE_---1RG_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_0RD0LB_0RA1RD_1LF1RE_---1LG_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4905_13 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1LG_1LA0RF_0LC1LE_1RG0LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD1RG_1RA0LF_0RC1RE_1LG0RC_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4905_14 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD---_1LE1LD_1RF0LD_0LF1RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_1LD---_1RE1RD_1LF0RD_0RF1LG_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4905_15 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD1LB_0RE0RG_1LF0RA_1LC1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_1LD1RB_0LE0LG_1RF0LA_1RC1RF_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4905_16 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_1LE1LE_1LA0LD_0RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0LA_1RE1RE_1RA0RD_0LA1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4905_17 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RD_---1LA_1LA0LA_1LF0RG_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0LD_---1RA_1RA0RA_1RF0LG_1LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4905_18 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RC_1LA0RG_1LA0LC_0RB0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LC_1RA0LG_1RA0RC_0LB0RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4905_19 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RE_1LA0LC_0LB0LD_1RG---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LE_1RA0RC_0RB0RD_1LG---_0LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4905_20 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RF_1LE1LE_1LA0LD_0LF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LF_1RE1RE_1RA0RD_0RF1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4905_21 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD1RA_0LE1LD_1RF1LE_0RA0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0RD1LA_0RE1RD_1LF1RE_0LA0RD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4905_22 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD1RA_1RE1LE_1RF0LD_0RA1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0RD1LA_1LE1RE_1LF0RD_0LA1RC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4905_23 : ~halts (TM_from_str "1RB0LF_0LC0RA_0LC1LD_1RE1LA_0LG1RA_1LA0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_0RC1RD_1LE1RA_0RG1LA_1RA0RE_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4905_24 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1LD_1LE1LC_1LB1LG_1RA1LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1RD_1RE1RC_1RB1RG_1LA1RD_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
