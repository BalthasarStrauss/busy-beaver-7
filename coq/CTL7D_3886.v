(* CTL7D_3886.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3886) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3886_00 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RA1LA_0RE1LE_---0LC_1RG0LG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0LA1RA_0LE1RE_---0RC_1LG0RG_1RD1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3886_01 : ~halts (TM_from_str "1RB1LF_1LC1RD_1RG1LA_0LA0RE_1LF0RC_1RA0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1LG1RA_0RA0LE_1RF0LC_1LA0RA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3886_02 : ~halts (TM_from_str "1RB1LF_1RC0LB_0RD0RF_1LE0RE_0LA0LB_1LG0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_0LD0LF_1RE0LE_0RA0RB_1RG0RE_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3886_03 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD0RG_1RE0LF_1LA1LB_1RA1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD0LG_1LE0RF_1RA1RB_1LA1LB_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3886_04 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD0LC_0LE0RD_0LG1LA_1RD1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_1LD0RC_0RE0LD_0RG1RA_1LD1RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3886_05 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD0RG_1RE0RF_1LB1RC_0LA0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD0LG_1LE0LF_1RB1LC_0RA0RF_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3886_06 : ~halts (TM_from_str "1RB1LF_1RC1LA_1LD0LG_1RE1LD_1LB0RD_1RA0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_1RD0RG_1LE1RD_1RB0LD_1LA0RC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3886_07 : ~halts (TM_from_str "1RB1LF_1RC1LD_1LB0RD_1RE0LB_---0RF_1LG0LA_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RD_1RB0LD_1LE0RB_---0LF_1RG0RA_1RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3886_08 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD0LF_1RE1RB_1LC---_1LB1LA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RG_0LD0RF_1LE1LB_1RC---_1RB1RA_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3886_09 : ~halts (TM_from_str "1RB1LF_1RC1LG_1LD1RA_1RE0LD_0LA0RB_1LE1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RG_1RD1LA_1LE0RD_0RA0LB_1RE1RC_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3886_10 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD0RE_0LE---_1LF0RF_1LB0LA_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RG_1LD0LE_0RE---_1RF0LF_1RB0RA_1RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3886_11 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LF_1LE1LD_1RF0LC_1RG0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RF_1RE1RD_1LF0RC_1LG0LA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3886_12 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LG_1LE1LD_1RA0LC_1RG1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RG_1RE1RD_1LA0RC_1LG1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3886_13 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD0LF_1RE0RC_0LB0RG_1LC0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1LD0RF_1LE0LC_0RB0LG_1RC0RA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3886_14 : ~halts (TM_from_str "1RB1LF_1RC1RG_0LD1RA_1RB1LE_---0RA_1LG0RA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_0RD1LA_1LB1RE_---0LA_1RG0LA_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3886_15 : ~halts (TM_from_str "1RB1LF_1RC1RG_0LD1RA_1RB1LE_---1RA_1LG0RA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_0RD1LA_1LB1RE_---1LA_1RG0LA_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3886_16 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LE1LA_1LC1RD_1LA0RF_---0LC_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LD_1RE1RA_1RC1LD_1RA0LF_---0RC_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3886_17 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RB_0RE1RG_1LF1LF_1LD0LG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD1LB_0LE1LG_1RF1RF_1RD0RG_0RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3886_18 : ~halts (TM_from_str "1RB1LG_0RC0LA_0RD1RG_1RE1RB_1RF0LE_1LB---_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_0LD1LG_1LE1LB_1LF0RE_1RB---_0RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3886_19 : ~halts (TM_from_str "1RB1LG_0RC0RB_1RD---_1RE1RB_1LF0RE_1LE1LA_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_1LD---_1LE1LB_1RF0LE_1RE1RA_0RG0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3886_20 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA1LA_1LE1RE_0RF1RB_---1RG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA1RA_1RE1LE_0LF1LB_---1LG_1RA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3886_21 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD1LD_1LC1LE_---0LF_1LG0LD_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LG_1LD1RD_1RC1RE_---0RF_1RG0RD_1RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3886_22 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LC1LD_1LA1LA_0RF0RE_0LD0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_1RC1RD_1RA1RA_0LF0LE_0RD0RC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3886_23 : ~halts (TM_from_str "1RB1LG_1LC---_1LF1RD_0RF0RE_0RC1RB_0LG0LD_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1RF1LD_0LF0LE_0LC1LB_0RG0RD_0RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3886_24 : ~halts (TM_from_str "1RB1LG_1LC0LC_1LE0LD_1RE1RF_0RF1LA_1LB1RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RC_1RE0RD_1LE1LF_0LF1RA_1RB1LD_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
