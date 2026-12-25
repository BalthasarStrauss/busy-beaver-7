(* CTL7D_988.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 988) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_988_00 : ~halts (TM_from_str "1RB1LC_1LC1RG_0LD1LD_1RE0LG_0RF0LA_---1RA_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LG_0RD1RD_1LE0RG_0LF0RA_---1LA_1LB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_988_01 : ~halts (TM_from_str "1RB1LC_1LC1RG_0RF0LD_1LE0LA_0LB0RB_0RA1RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LG_0LF0RD_1RE0RA_0RB0LB_0LA1LC_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_988_02 : ~halts (TM_from_str "1RB1LC_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_988_03 : ~halts (TM_from_str "1RB1LC_1RC---_0LC0RD_1LE1RA_1LF0LF_0LG0LE_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_0RC0LD_1RE1LA_1RF0RF_0RG0RE_1LG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_988_04 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0LD_1RE0LC_1RF1LF_1LC1RG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1RD0RD_1LE0RC_1LF1RF_1RC1LG_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_988_05 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0LF_0LE0LD_1RF0RC_1RE1RG_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1RD0RF_0RE0RD_1LF0LC_1LE1LG_1LC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_988_06 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RD_1RG0LE_1RF1LE_0LE0RC_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LD_1LG0RE_1LF1RE_0RE0LC_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_988_07 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RE_1LE0LD_1RA1RF_0RG1RC_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LE_1RE0RD_1LA1LF_0LG1LC_1RC0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_988_08 : ~halts (TM_from_str "1RB1LC_1RC---_1LD1RG_0LA1LE_0LF1LF_0RA0LD_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1RD1LG_0RA1RE_0RF1RF_0LA0RD_0LC1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_988_09 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0LG_0RE1LG_1RF0LC_1LA0RA_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD0RG_0LE1RG_1LF0RC_1RA0LA_0RD1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_988_10 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0RF_0LE0RG_0LF1LE_0LA1LF_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD0LF_0RE0LG_0RF1RE_0RA1RF_0RE0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_988_11 : ~halts (TM_from_str "1RB1LC_1RC0LA_1RD0LC_0RE0RA_1LF1RG_1LA1LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RA_1LD0RC_0LE0LA_1RF1LG_1RA1RE_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_988_12 : ~halts (TM_from_str "1RB1LC_1RC0LA_1RD0RF_1RE1RA_1LA---_1RB0LG_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RA_1LD0LF_1LE1LA_1RA---_1LB0RG_1RF1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_988_13 : ~halts (TM_from_str "1RB1LC_1RC0LA_1RD0RF_1RE1RA_1LF---_1RB0LG_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RA_1LD0LF_1LE1LA_1RF---_1LB0RG_1RF1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_988_14 : ~halts (TM_from_str "1RB1LC_1RC0LA_1RD1RE_0LE0RA_0RC0LF_---0LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RA_1LD1LE_0RE0LA_0LC0RF_---0RG_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_988_15 : ~halts (TM_from_str "1RB1LC_1RC0LB_0RD---_1RE0RG_1LF0RA_0LB1LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RB_0LD---_1LE0LG_1RF0LA_0RB1RG_0RF0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_988_16 : ~halts (TM_from_str "1RB1LC_1RC0LB_1RD0LG_1RE0RB_0LF1LC_0LB1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RB_1LD0RG_1LE0LB_0RF1RC_0RB1RF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_988_17 : ~halts (TM_from_str "1RB1LC_1RC0LC_0LA1LD_1LB1RE_1RG0RF_1RD1LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RC_0RA1RD_1RB1LE_1LG0LF_1LD1RC_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_988_18 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LD0LC_1RE1LB_0LF1RF_1RG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RD_1RD0RC_1LE1RB_0RF1LF_1LG0LA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_988_19 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LD0LC_1RE1LB_0RD1RF_1RG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RD_1RD0RC_1LE1RB_0LD1LF_1LG0LA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_988_20 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LD0LC_1RE1LB_1RC1RF_1RG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RD_1RD0RC_1LE1RB_1LC1LF_1LG0LA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_988_21 : ~halts (TM_from_str "1RB1LC_1RC0LE_0RD1RF_1LE---_1LB0LB_1LA0RG_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RE_0LD1LF_1RE---_1RB0RB_1RA0LG_0RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_988_22 : ~halts (TM_from_str "1RB1LC_1RC0LE_1LD0RA_---1LE_0LG0LF_1RG1LB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RE_1RD0LA_---1RE_0RG0RF_1LG1RB_0LA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_988_23 : ~halts (TM_from_str "1RB1LC_1RC0LE_1RD0RA_1LB0RC_1LF1LE_0RG1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RE_1LD0LA_1RB0LC_1RF1RE_0LG1LF_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_988_24 : ~halts (TM_from_str "1RB1LC_1RC0LE_1RD0RB_1LE1RF_1LB0LB_1RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RE_1LD0LB_1RE1LF_1RB0RB_1LA0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
