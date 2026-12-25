(* CTL7D_819.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 819) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_819_00 : ~halts (TM_from_str "1RB0RG_1RC1RG_0LD---_1RF1LE_1LF0LD_0RG1RD_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LG_0RD---_1LF1RE_1RF0RD_0LG1LD_1LE1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_819_01 : ~halts (TM_from_str "1RB0RG_1RC1RG_0RD0RB_1LE---_1LF0LF_1RC0LE_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LG_0LD0LB_1RE---_1RF0RF_1LC0RE_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_819_02 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD1LC_1RB0LE_---1LF_1RA0LD_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LG_1RD1RC_1LB0RE_---1RF_1LA0RD_1LD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_819_03 : ~halts (TM_from_str "1RB1LA_0LA0LC_1LD0LD_1LE1LB_0RF1RE_1LC1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0RC_1RD0RD_1RE1RB_0LF1LE_1RC1LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_819_04 : ~halts (TM_from_str "1RB1LA_0LA0RC_0RD0RE_1LD0LA_1RF0LD_1RA1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0LC_0LD0LE_1RD0RA_1LF0RD_1LA1LG_---0LC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_819_05 : ~halts (TM_from_str "1RB1LA_0LA0RC_0RD1RE_1LB0LG_1RF1LE_---1RG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0LC_0LD1LE_1RB0RG_1LF1RE_---1LG_1LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_819_06 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RF_0RE0LA_---1RC_1LG0RG_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LF_0LE0RA_---1LC_1RG0LG_0LD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_819_07 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RF_1LE1LG_1LA0LD_1LD1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LF_1RE1RG_1RA0RD_1RD1LB_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_819_08 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RF_1LE1LG_1RA0LD_1LD1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LF_1RE1RG_1LA0RD_1RD1LB_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_819_09 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD0LD_1RE1LG_1LF0LB_0LC1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0LC_1LD0RD_1LE1RG_1RF0RB_0RC1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_819_10 : ~halts (TM_from_str "1RB1LA_0LA1LC_---0LD_0RE0LF_1LF1RF_1RG1LC_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_---0RD_0LE0RF_1RF1LF_1LG1RC_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_819_11 : ~halts (TM_from_str "1RB1LA_0LA1LC_---0LD_1RE0LE_0RF1LC_1LG1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_---0RD_1LE0RE_0LF1RC_1RG1LE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_819_12 : ~halts (TM_from_str "1RB1LA_0LA1LC_---0LD_1RE0LE_1RF1LC_1LA0LG_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_---0RD_1LE0RE_1LF1RC_1RA0RG_1LE0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_819_13 : ~halts (TM_from_str "1RB1LA_0LA1LC_---0LD_1RE0LG_0RF1LA_1LD1RG_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_---0RD_1LE0RG_0LF1RA_1RD1LG_0LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_819_14 : ~halts (TM_from_str "1RB1LA_0LA1LC_0LG1LD_1RE0LB_0RF1RE_1LB1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_0RG1RD_1LE0RB_0LF1LE_1RB1LF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_819_15 : ~halts (TM_from_str "1RB1LA_0LA1LC_1LD1RD_1RG1LE_---0LF_0RC0LD_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_1RD1LD_1LG1RE_---0RF_0LC0RD_1RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_819_16 : ~halts (TM_from_str "1RB1LA_0LA1LC_1LG0LD_1LE1LB_0RF1RE_1LC1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_1RG0RD_1RE1RB_0LF1LE_1RC1LD_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_819_17 : ~halts (TM_from_str "1RB1LA_0LA1LC_1LG1RD_0RC1LE_---0LF_1RD0LD_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_1RG1LD_0LC1RE_---0RF_1LD0RD_1LG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_819_18 : ~halts (TM_from_str "1RB1LA_0LA1LC_1LG1RD_0RC1LE_---0LF_1RD0LG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_1RG1LD_0LC1RE_---0RF_1LD0RG_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_819_19 : ~halts (TM_from_str "1RB1LA_0LA1LC_1RA0LD_1RE0LE_0RF1LG_1LC1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_1LA0RD_1LE0RE_0LF1RG_1RC1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_819_20 : ~halts (TM_from_str "1RB1LA_0LA1LC_1RD0LC_0RB0RE_0LF1RF_1RG0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_1LD0RC_0LB0LE_0RF1LF_1LG0RB_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_819_21 : ~halts (TM_from_str "1RB1LA_0LA1LC_1RE0LD_1RC1LG_0RF1RE_1LD1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_1LE0RD_1LC1RG_0LF1LE_1RD1LF_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_819_22 : ~halts (TM_from_str "1RB1LA_0LA1RC_0LD1LG_---1RE_1RF0RA_1RA0LG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_0RD1RG_---1LE_1LF0LA_1LA0RG_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_819_23 : ~halts (TM_from_str "1RB1LA_0LA1RC_1LB0RD_1RE1LF_0RF1RB_1LD0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1RB0LD_1LE1RF_0LF1LB_1RD0LG_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_819_24 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD1RF_1RE1LD_1LF0RD_---0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD1LF_1LE1RD_1RF0LD_---0RG_0RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
