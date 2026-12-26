(* CTL7D_1275.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1275) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1275_00 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RE0LD_0LB0LG_1RF0RA_0RC---_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RC_1LE0RD_0RB0RG_1LF0LA_0LC---_1RD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1275_01 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LD0LB_1RB1LG_1LB0RF_1RB1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1RD0RB_1LB1RG_1RB0LF_1LB1RA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1275_02 : ~halts (TM_from_str "1RB1LC_1LC1LB_0LD0LC_1RD0RE_1RF0LB_1LA1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RB_0RD0RC_1LD0LE_1LF0RB_1RA1LG_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1275_03 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LF1LA_1RG0RE_1LC1RA_0RA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_0RF1RA_1LG0LE_1RC1LA_0LA0RC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1275_04 : ~halts (TM_from_str "1RB1LC_1RC---_0RD0RF_1LE0LD_1LF0RA_1RG0LA_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_0LD0LF_1RE0RD_1RF0LA_1LG0RA_1LE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1275_05 : ~halts (TM_from_str "1RB1LC_1RC0LG_1RD0LE_1LC0RA_0LF1LE_0RC0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RG_1LD0RE_1RC0LA_0RF1RE_0LC0RB_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1275_06 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LA0LD_0LE1LB_0RC1LG_1LC1RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RA0RD_0RE1RB_0LC1RG_1RC1LB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1275_07 : ~halts (TM_from_str "1RB1LC_1RC0RF_1RD1LE_1LA0RA_1LB0LC_0RG1LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1LD1RE_1RA0LA_1RB0RC_0LG1RE_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1275_08 : ~halts (TM_from_str "1RB1LC_1RC1LE_0LD1LG_1LA1LD_0RF1RF_1RD1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RE_0RD1RG_1RA1RD_0LF1LF_1LD1LE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1275_09 : ~halts (TM_from_str "1RB1LC_1RC1LE_0RD0RF_1LE0LA_0LE1LD_0RB0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RE_0LD0LF_1RE0RA_0RE1RD_0LB0LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1275_10 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA0LD_1LC0LG_---0LF_0RB1RA_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RA0RD_1RC0RG_---0RF_0LB1LA_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1275_11 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LA0LD_1RE1LG_0LA0RB_---1RB_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RA0RD_1LE1RG_0RA0LB_---1LB_0LF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1275_12 : ~halts (TM_from_str "1RB1LD_0LC1RE_0RA1RD_1LA0LA_0RB0RF_0RG0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_0LA1LD_1RA0RA_0LB0LF_0LG0RE_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1275_13 : ~halts (TM_from_str "1RB1LD_1LC0LB_1RD0LB_1RE0RC_0RA0RF_0RB0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RB_1LD0RB_1LE0LC_0LA0LF_0LB0LG_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1275_14 : ~halts (TM_from_str "1RB1LD_1LC0LE_0RD1RD_1LB1RC_---1LF_0LG1RB_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_0LD1LD_1RB1LC_---1RF_0RG1LB_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1275_15 : ~halts (TM_from_str "1RB1LD_1LC0RE_---0RA_0LE0LG_1LF0LB_1RC0RD_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_---0LA_0RE0RG_1RF0RB_1LC0LD_1RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1275_16 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RC_1LA0LA_1RC1RF_0RG0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA1LC_1RA0RA_1LC1LF_0LG0LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1275_17 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LG1RA_---0LE_1RF0LF_0RB1LD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RG1LA_---0RE_1LF0RF_0LB1RD_1LA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1275_18 : ~halts (TM_from_str "1RB1LD_1RC0LD_1RD0RB_1LA1RE_---0LF_0LG0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1LD0LB_1RA1LE_---0RF_0RG0RF_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1275_19 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RE_1LG1LB_0RB1RA_1RE1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RA0LE_1RG1RB_0LB1LA_1LE1RF_---1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1275_20 : ~halts (TM_from_str "1RB1LD_1RC0LF_1RD1RG_1RE0RF_1LF1LB_0LA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1LD1LG_1LE0LF_1RF1RB_0RA0RE_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1275_21 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA0RE_---0LE_1LF1LG_1LA0LF_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA0LE_---0RE_1RF1RG_1RA0RF_1LC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1275_22 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LD1RA_0LB0LE_1RA0LF_0LG0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RD1LA_0RB0RE_1LA0RF_0RG0RD_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1275_23 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA0RF_0LA1LE_0RC1LA_0RG1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA0LF_0RA1RE_0LC1RA_0LG1RD_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1275_24 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LC_---0LE_1LC0LG_0RE1LA_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RC_---0RE_1RC0RG_0LE1RA_1LF1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
