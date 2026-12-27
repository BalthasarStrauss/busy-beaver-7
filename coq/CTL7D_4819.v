(* CTL7D_4819.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4819) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4819_00 : ~halts (TM_from_str "1RB0RF_0LC0LG_---1LD_1RE0RF_1LG1RA_1RD0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RG_---1RD_1LE0LF_1RG1LA_1LD0RG_1RF0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4819_01 : ~halts (TM_from_str "1RB0RF_0LC0RA_0LD1LD_1LE1RG_1LA0LB_0RE1LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_0RD1RD_1RE1LG_1RA0RB_0LE1RE_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4819_02 : ~halts (TM_from_str "1RB0RF_0LC1LB_---1LD_1LE0LD_1RA1RE_1RG1RB_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RB_---1RD_1RE0RD_1LA1LE_1LG1LB_1LB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4819_03 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RG_1LE0RG_0LF1LD_1LG0LC_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LG_1RE0LG_0RF1RD_1RG0RC_0RA0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4819_04 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1RA_1LE1RC_1RF0LE_1LG0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD1LA_1RE1LC_1LF0RE_1RG0LD_0RD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4819_05 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD1RB_0LE---_1LF1LE_0LA0LG_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD1LB_0RE---_1RF1RE_0RA0RG_0LG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4819_06 : ~halts (TM_from_str "1RB0RF_1LC---_1LF0LD_0RE0LE_1LC0LA_1RG0RD_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RF0RD_0LE0RE_1RC0RA_1LG0LD_1LE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4819_07 : ~halts (TM_from_str "1RB0RF_1LC0LD_0LE1LA_1RC0LD_1LG1RD_1LE0RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_0RE1RA_1LC0RD_1RG1LD_1RE0LF_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4819_08 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1LB_0LE0LC_1LA1LB_1RG1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1RB_0RE0RC_1RA1RB_1LG1LB_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4819_09 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RA0LD_1LE0LD_0LB0LG_0RC0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LA0RD_1RE0RD_0RB0RG_0LC0LB_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4819_10 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RA0LD_1LE1LF_0LB0LG_0RC0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LA0RD_1RE1RF_0RB0RG_0LC0LB_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4819_11 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LE1LD_1LE1LG_1RF1LB_0RA0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_0RE1RD_1RE1RG_1LF1RB_0LA0RE_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4819_12 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LA0LB_0LB1RE_1RF---_1LB0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1RA0RB_0RB1LE_1LF---_1RB0LG_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4819_13 : ~halts (TM_from_str "1RB0RF_1LC1LA_---0RD_0LA1LE_1LF0LB_1RG0LE_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_---0LD_0RA1RE_1RF0RB_1LG0RE_1LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4819_14 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RE0LD_0LB1LB_---0RF_0RG1RA_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1LE0RD_0RB1RB_---0LF_0LG1LA_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4819_15 : ~halts (TM_from_str "1RB0RF_1LC1LC_1LD0LB_1RE0LC_1RA0RD_1RG---_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_1RD0RB_1LE0RC_1LA0LD_1LG---_1RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4819_16 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RE1LD_0LB0RA_0RF1RE_---1RD_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_1LE1RD_0RB0LA_0LF1LE_---1LD_1RD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4819_17 : ~halts (TM_from_str "1RB0RF_1LC1RA_---1LD_0LE1LG_1LA0LC_1RE1RB_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_---1RD_0RE1RG_1RA0RC_1LE1LB_1RF1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4819_18 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RA0LD_0LC1LE_1LA0LC_0RG---_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LA0RD_0RC1RE_1RA0RC_0LG---_1LD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4819_19 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LE1LD_1LC1LG_0RF0LC_1LA1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LB_1RE1RD_1RC1RG_0LF0RC_1RA1LA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4819_20 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RB0LD_1LC1LG_1RA---_1RC0LE_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LB0RD_1RC1RG_1LA---_1LC0RE_1LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4819_21 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1LC_0RF0LE_0LC0LD_1RC1RG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1RC_0LF0RE_0RC0RD_1LC1LG_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4819_22 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RA_1RE0LD_1RF0RB_1LG0LE_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1LA_1LE0RD_1LF0LB_1RG0RE_1RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4819_23 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0LD_0LE1RD_1RA1LC_0RE0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0RD_0RE1LD_1LA1RC_0LE0LG_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4819_24 : ~halts (TM_from_str "1RB0RG_0LC0RC_1LD1RC_1RA0RE_1LF1RE_0LD0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LC_1RD1LC_1LA0LE_1RF1LE_0RD0RF_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
