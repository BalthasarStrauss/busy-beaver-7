(* CTL7D_706.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 706) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_706_00 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RG0LD_1RE1LD_0RF1LC_1RA0LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LG0RD_1LE1RD_0LF1RC_1LA0RF_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_706_01 : ~halts (TM_from_str "1RB0RF_1LC0RD_---0RB_1LE0LA_0LF1LE_1RG0LG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_---0LB_1RE0RA_0RF1RE_1LG0RG_1LD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_706_02 : ~halts (TM_from_str "1RB0RF_1LC0RD_---1LD_0LE1RF_0RA0LB_1LA0LG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_---1RD_0RE1LF_0LA0RB_1RA0RG_1LA1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_706_03 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LA1LA_1LC1RE_0RD0LG_0LE0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_0RA1RA_1RC1LE_0LD0RG_0RE0RF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_706_04 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LA1LD_1RE0LC_---1RA_1LC1RG_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_0RA1RD_1LE0RC_---1LA_1RC1LG_1LC1RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_706_05 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LD1LC_1RA0LE_0RC1LD_1LE1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_0RD1RC_1LA0RE_0LC1RD_1RE1LG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_706_06 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LD1LC_1RE0LG_0RA1RB_---1RD_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_0RD1RC_1LE0RG_0LA1LB_---1LD_1RB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_706_07 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LD1LC_1RE0LG_0RA1RB_---1RD_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_0RD1RC_1LE0RG_0LA1LB_---1LD_1RB1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_706_08 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LF0LD_0LE0RG_0RF0LF_1RA0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_0RF0RD_0RE0LG_0LF0RF_1LA0RF_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_706_09 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RE0LD_1RE0LG_1RA1RA_1RC---_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_0LE0RD_1LE0RG_1LA1LA_1LC---_1RD1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_706_10 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LC1LA_1RA0RE_0RD0RB_---1LG_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1RC1RA_1LA0LE_0LD0LB_---1RG_0RG1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_706_11 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LG1LA_1LC0RE_1RA---_1RF0LD_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1RG1RA_1RC0LE_1LA---_1LF0RD_1LG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_706_12 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LG1LA_1LC0RE_1RA---_1RF0LD_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1RG1RA_1RC0LE_1LA---_1LF0RD_1LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_706_13 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RA1LA_1RC0RE_1LB---_0RC0LG_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LA1RA_1LC0LE_1RB---_0LC0RG_1RF1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_706_14 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RE0LD_1LB0LE_0RA1LA_---1RG_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LE0RD_1RB0RE_0LA1RA_---1LG_1LD1LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_706_15 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RE0LD_1LC0LD_1RB0RA_0RE0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LE0RD_1RC0RD_1LB0LA_0LE0LG_0RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_706_16 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RE1LD_0LC0RG_0RA---_0LC0LD_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LE1RD_0RC0LG_0LA---_0RC0RD_1LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_706_17 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RE1LD_0RE1LB_---0RF_1RG0LB_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LE1RD_0LE1RB_---0LF_1LG0RB_1LA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_706_18 : ~halts (TM_from_str "1RB0RF_1LC0RE_---0LD_1LA1LG_1RA0LG_1RA1RE_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_---0RD_1RA1RG_1LA0RG_1LA1LE_1RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_706_19 : ~halts (TM_from_str "1RB0RF_1LC0RE_---0LD_1LA1LG_1RA0LG_1RA1RF_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_---0RD_1RA1RG_1LA0RG_1LA1LF_1RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_706_20 : ~halts (TM_from_str "1RB0RF_1LC0RE_---1LD_0RB0LE_0LF1LE_1RG1LD_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_---1RD_0LB0RE_0RF1RE_1LG1RD_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_706_21 : ~halts (TM_from_str "1RB0RF_1LC0RE_---1LD_1LE0LA_1RA1LG_1LD1RA_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_---1RD_1RE0RA_1LA1RG_1RD1LA_0RC1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_706_22 : ~halts (TM_from_str "1RB0RF_1LC0RE_---1LD_1LE1LB_0RA1RA_1LG0LF_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_---1RD_1RE1RB_0LA1LA_1RG0RF_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_706_23 : ~halts (TM_from_str "1RB0RF_1LC0RE_---1RD_1RG1LB_0LF1LE_1RD0LD_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_---1LD_1LG1RB_0RF1RE_1LD0RD_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_706_24 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD1LC_0LE0LD_1LA1RA_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_0RD1RC_0RE0RD_1RA1LA_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
