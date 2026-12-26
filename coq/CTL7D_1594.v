(* CTL7D_1594.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1594) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1594_00 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD1RA_1LE---_1RF0LB_---0RG_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RG_1RD1LA_1RE---_1LF0RB_---0LG_1RB1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1594_01 : ~halts (TM_from_str "1RB1RE_0RC1RA_0LD---_0RE0LG_0RF0LD_1LG1RD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_0RD---_0LE0RG_0LF0RD_1RG1LD_1RA1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1594_02 : ~halts (TM_from_str "1RB1RE_0RC1RA_0LD0RD_1LE1RB_0LF1LF_1LA0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_0RD0LD_1RE1LB_0RF1RF_1RA0LG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1594_03 : ~halts (TM_from_str "1RB1RE_0RC1RA_0RD1RB_0LE0LB_1LF1RG_0LA0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_0LD1LB_0RE0RB_1RF1LG_0RA0RF_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1594_04 : ~halts (TM_from_str "1RB1RE_0RC1RA_0RD1RB_0LE0LG_1LF1RG_0LA0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_0LD1LB_0RE0RG_1RF1LG_0RA0RF_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1594_05 : ~halts (TM_from_str "1RB1RE_0RC1RA_0RD1RB_0LE0RD_1LF0RG_0LA0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_0LD1LB_0RE0LD_1RF0LG_0RA0RF_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1594_06 : ~halts (TM_from_str "1RB1RE_0RC1RA_0RD1RB_0LE0RD_1LF1RG_0LA0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_0LD1LB_0RE0LD_1RF1LG_0RA0RF_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1594_07 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD0LC_1LA1LF_0RB0LC_---0LG_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_1RD0RC_1RA1RF_0LB0RC_---0RG_0RC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1594_08 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD0RF_0RA1RG_1LC1RB_---1LE_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_1RD0LF_0LA1LG_1RC1LB_---1RE_0LE0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1594_09 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD0RG_0RA0RG_1LF1RB_1LC1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_1RD0LG_0LA0LG_1RF1LB_1RC1RF_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1594_10 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD1LE_0LE1LF_0RA0LC_1LG1LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_1RD1RE_0RE1RF_0LA0RC_1RG1RB_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1594_11 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD1RB_0LE0LD_1RG0LF_1LD0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_1RD1LB_0RE0RD_1LG0RF_1RD0LA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1594_12 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD1RB_0LE0LD_1RG0LF_1LD0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_1RD1LB_0RE0RD_1LG0RF_1RD0LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1594_13 : ~halts (TM_from_str "1RB1RE_0RC1RA_1RD---_0LA1RG_1LF1LG_0LA0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_1LD---_0RA1LG_1RF1RG_0RA0RF_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1594_14 : ~halts (TM_from_str "1RB1RE_0RC1RA_1RD---_0RE0LG_1RF0LD_1LF1LA_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_1LD---_0LE0RG_1LF0RD_1RF1RA_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1594_15 : ~halts (TM_from_str "1RB1RE_0RC1RA_1RD---_1LE1RF_1LG1LF_0RA0LE_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_1LD---_1RE1LF_1RG1RF_0LA0RE_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1594_16 : ~halts (TM_from_str "1RB1RE_0RC1RA_1RD0RA_0LE1RB_1LG0RF_0LE---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_1LD0LA_0RE1LB_1RG0LF_0RE---_0RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1594_17 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD0LE_1LA0RB_1LD1LF_1LG1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD0RE_1RA0LB_1RD1RF_1RG1RC_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1594_18 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD0RF_1LA0LC_0RG0RD_1LC0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD0LF_1RA0RC_0LG0LD_1RC0LA_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1594_19 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD0RG_1LA0LC_0RC0RF_---0LC_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD0LG_1RA0RC_0LC0LF_---0RC_1RC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1594_20 : ~halts (TM_from_str "1RB1RE_0RC1RB_1RD1RE_1LE1LB_---1LF_1LA0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LB_1LD1LE_1RE1RB_---1RF_1RA0RG_1LC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1594_21 : ~halts (TM_from_str "1RB1RE_0RC1RB_1RD1RE_1LE1RB_---1LF_1LA0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LB_1LD1LE_1RE1LB_---1RF_1RA0RG_1LC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1594_22 : ~halts (TM_from_str "1RB1RE_0RC1RC_1LC0RD_0LE0LD_1RF1LD_0RA1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LC_1RC0LD_0RE0RD_1LF1RD_0LA1LG_1RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1594_23 : ~halts (TM_from_str "1RB1RE_0RC1RC_1LD0RA_1LA0LF_0RD0RB_1LG1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LC_1RD0LA_1RA0RF_0LD0LB_1RG1LF_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1594_24 : ~halts (TM_from_str "1RB1RE_0RC1RC_1LD0RD_0LA0LF_0LB---_1RA1LG_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LC_1RD0LD_0RA0RF_0RB---_1LA1RG_0RB1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
