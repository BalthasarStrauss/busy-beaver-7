(* CTL7D_6018.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6018) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6018_00 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LD0RA_1RA1RE_---0LF_1RC0LG_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LD_1RD0LA_1LA1LE_---0RF_1LC0RG_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6018_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF0LD_0LE0LC_1LF1LD_1RG0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF0RD_0RE0RC_1RF1RD_1LG0RB_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6018_02 : ~halts (TM_from_str "1RB1LA_1LC0RB_0LE0LD_0LC1LF_0RE1RA_0LG0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LB_0RE0RD_0RC1RF_0LE1LA_0RG0RE_1RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6018_03 : ~halts (TM_from_str "1RB1LA_1LC0RD_1RF1RD_1RC0LE_0RC1LE_1LG0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1LF1LD_1LC0RE_0LC1RE_1RG0LG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6018_04 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RB1LD_0LE0RG_1RF0LD_1RA0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_0LB1RD_0RE0LG_1LF0RD_1LA0LE_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6018_05 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LA1RF_0RG1LE_0RF0LA_1LD1RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1RA1LF_0LG1RE_0LF0RA_1RD1LC_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6018_06 : ~halts (TM_from_str "1RB1LB_0RC0RE_1LD1RA_1LB1LC_1RG1RF_0RC1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LE_1RD1LA_1RB1RC_1LG1LF_0LC1RG_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6018_07 : ~halts (TM_from_str "1RB1LB_1LC---_1RD0LC_0RE0LD_0RF1RE_1LG1RF_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC---_1LD0RC_0LE0RD_0LF1LE_1RG1LF_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6018_08 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0RC_1LF1RD_1LG0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RF_1RD0LC_1LE0LC_1RF1LD_1RG0RA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6018_09 : ~halts (TM_from_str "1RB1LB_1LC0RE_---1LD_1LA1RF_1LG0RF_1RE0LD_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_---1RD_1RA1LF_1RG0LF_1LE0RD_0RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6018_10 : ~halts (TM_from_str "1RB1LB_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LA_0RE0LD_0RG0LB_0RF---_0LA1RD_0RC1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6018_11 : ~halts (TM_from_str "1RB1LB_1LC1RE_---1LD_1LA1RE_1RF0LB_1LG0RE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_---1RD_1RA1LE_1LF0RB_1RG0LE_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6018_12 : ~halts (TM_from_str "1RB1LB_1RC---_1LD0RA_1LE0LD_0RC1LF_1RD0LG_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC---_1RD0LA_1RE0RD_0LC1RF_1LD0RG_1LF0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6018_13 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_0LF0LE_1LG0LD_1RE---_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_0RF0RE_1RG0RD_1LE---_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6018_14 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LF_1LE0RB_1LF0LD_0RG1LE_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RF_1RE0LB_1RF0RD_0LG1RE_0LC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6018_15 : ~halts (TM_from_str "1RB1LC_0LC---_1LF1LD_1RE0RE_0RG0LA_0LD1LA_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC---_1RF1RD_1LE0LE_0LG0RA_0RD1RA_0RC1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6018_16 : ~halts (TM_from_str "1RB1LC_0RC---_1LD1RC_0RC1LE_0RA0LF_0LG1LG_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1RD1LC_0LC1RE_0LA0RF_0RG1RG_0RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6018_17 : ~halts (TM_from_str "1RB1LC_0RC0RG_0RD0RF_1LE---_0LE1RA_1LF0RB_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LG_0LD0LF_1RE---_0RE1LA_1RF0LB_0LB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6018_18 : ~halts (TM_from_str "1RB1LC_0RC1RD_0RD0RF_1LE1LG_0LE1RA_1LF0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_0LD0LF_1RE1RG_0RE1LA_1RF0LB_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6018_19 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LA0RG_1LE---_1LG0RF_0RG1RF_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_1RA0LG_1RE---_1RG0LF_0LG1LF_1RE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6018_20 : ~halts (TM_from_str "1RB1LC_1LA0LD_0RD1LE_1RF0RC_0LB0LE_1RG1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_0LD1RE_1LF0LC_0RB0RE_1LG1LD_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6018_21 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RB0LA_1RF0LE_1RA1RG_---0RE_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0LB0RA_1LF0RE_1LA1LG_---0LE_0LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6018_22 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD1LG_0LE---_0RE1RF_0RE0RB_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD1RG_0RE---_0LE1LF_0LE0LB_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6018_23 : ~halts (TM_from_str "1RB1LC_1RC0RE_1RD0RC_1LB0LB_1LG1LF_0LF1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1LD0LC_1RB0RB_1RG1RF_0RF1LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6018_24 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0LG_0RE1LC_1RF1RE_1LA1RG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1RD0RG_0LE1RC_1LF1LE_1RA1LG_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
