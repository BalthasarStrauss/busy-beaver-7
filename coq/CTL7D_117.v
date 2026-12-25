(* CTL7D_117.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 117) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_117_00 : ~halts (TM_from_str "1RB0RG_1RC0LB_0LD0RF_1LE1LD_0RF1RB_0RA1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0RD0LF_1RE1RD_0LF1LB_0LA1LF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_117_01 : ~halts (TM_from_str "1RB0RG_1RC0LB_0LD0RF_1LE1LD_0RF1RB_0RA1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0RD0LF_1RE1RD_0LF1LB_0LA1LF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_117_02 : ~halts (TM_from_str "1RB0RG_1RC0LB_0LD0RF_1LE1LD_0RF1RB_0RA1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0RD0LF_1RE1RD_0LF1LB_0LA1LF_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_117_03 : ~halts (TM_from_str "1RB0RG_1RC0LB_0LD0RF_1LE1LD_0RF1RB_0RA1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0RD0LF_1RE1RD_0LF1LB_0LA1LF_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_117_04 : ~halts (TM_from_str "1RB0RG_1RC0LB_0LD0RF_1LE1LD_0RF1RB_0RA1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0RD0LF_1RE1RD_0LF1LB_0LA1LF_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_117_05 : ~halts (TM_from_str "1RB0RG_1RC0LB_0LD0RG_1LE1LD_1LF1RB_0RA---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0RD0LG_1RE1RD_1RF1LB_0LA---_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_117_06 : ~halts (TM_from_str "1RB0RG_1RC0LB_0LD0RG_1LE1LD_1LF1RB_0RC---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0RD0LG_1RE1RD_1RF1LB_0LC---_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_117_07 : ~halts (TM_from_str "1RB0RG_1RC0LB_0LD1RF_1LE1LD_1RF1RB_---1LA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0RD1LF_1RE1RD_1LF1LB_---1RA_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_117_08 : ~halts (TM_from_str "1RB0RG_1RC0LC_0LD0RG_1LF1LE_---0LD_0LA0LB_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_0RD0LG_1RF1RE_---0RD_0RA0RB_1RF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_117_09 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LA_1LE0RF_1LB0LE_---1RA_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_0LD0RA_1RE0LF_1RB0RE_---1LA_1RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_117_10 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD1RA_0LA0LE_1LD0LF_1LE1RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_1RD1LA_0RA0RE_1RD0RF_1RE1LC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_117_11 : ~halts (TM_from_str "1RB0RG_1RC0LD_0RD---_1LE0RD_1LF1LE_1RA0LD_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_0LD---_1RE0LD_1RF1RE_1LA0RD_1LF0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_117_12 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RA_1LB0LE_0LF1LG_1LD---_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RB1LA_1RB0RE_0RF1RG_1RD---_0LA1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_117_13 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD0RB_1RA0LE_1RF1LB_0RD---_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RD0LB_1LA0RE_1LF1RB_0LD---_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_117_14 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD1LE_1RB1LD_1RF1LC_1RA0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0RD1RE_1LB1RD_1LF1RC_1LA0LA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_117_15 : ~halts (TM_from_str "1RB0RG_1RC0LE_0RD1LE_1LB1RF_1LF0LB_1RA0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0LD1RE_1RB1LF_1RF0RB_1LA0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_117_16 : ~halts (TM_from_str "1RB0RG_1RC0LE_0RD1LE_1LB1RG_1RF0LB_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0LD1RE_1RB1LG_1LF0RB_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_117_17 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RB_1LB1RA_0RC0LF_1LB0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD0LB_1RB1LA_0LC0RF_1RB0RE_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_117_18 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD---_0RE1LG_1LA1RE_1LG1LF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_0LD---_0LE1RG_1RA1LE_1RG1RF_1LA0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_117_19 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD1LE_1LD1RE_1RA0LB_1LE0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_0LD1RE_1RD1LE_1LA0RB_1RE0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_117_20 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD0RB_0RF0LE_1RD1LB_1RA0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD0LB_0LF0RE_1LD1RB_1LA0RE_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_117_21 : ~halts (TM_from_str "1RB0RG_1RC0LG_1RD---_0LE1LG_1RA0LF_1LE1LD_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RG_1LD---_0RE1RG_1LA0RF_1RE1RD_1LE0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_117_22 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LC1RD_1RE---_1LF0LB_0LA0LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_0RC1LD_1LE---_1RF0RB_0RA0RG_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_117_23 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD1LF_1LE1RE_1LC0RB_0LC0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_0LD1RF_1RE1LE_1RC0LB_0RC0RF_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_117_24 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RB_0LF0LE_0RC0LC_1LE0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LB_0RF0RE_0LC0RC_1RE0RE_1LD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
