(* CTL7D_2352.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2352) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2352_00 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0RB_1RE1RG_1LF1RE_1LB0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0LB_1LE1LG_1RF1LE_1RB0RF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2352_01 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_0LA1LE_1LA0RC_0RA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LF_0RA1RE_1RA0LC_0LA1LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2352_02 : ~halts (TM_from_str "1RB0LE_1RC0RC_0LD1RB_1RE1LA_1RF0LE_1LD1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_0RD1LB_1LE1RA_1LF0RE_1RD1LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2352_03 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LD1RG_1RF1LE_1LB0LC_0LD---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_0RD1LG_1LF1RE_1RB0RC_0RD---_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2352_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_1RG0RE_1LG1LA_1RD0RA_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD---_1LG0LE_1RG1RA_1LD0LA_1RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2352_05 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RF_1LE0LA_1LA0RC_0RG---_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1LF_1RE0RA_1RA0LC_0LG---_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2352_06 : ~halts (TM_from_str "1RB0LE_1RC1LD_1LB0RG_1LB0RA_0LF---_0RC0LA_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1RB0LG_1RB0LA_0RF---_0LC0RA_1LC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2352_07 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RF_0LE0LA_1RA0LA_0RD0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LF_0RE0RA_1LA0RA_0LD0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2352_08 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RG_0LE0LA_0RF0LA_1LA---_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LG_0RE0RA_0LF0RA_1RA---_0LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2352_09 : ~halts (TM_from_str "1RB0LE_1RC1RC_1LD0LG_1LE1LD_1RF0LC_0RA1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_1RD0RG_1RE1RD_1LF0RC_0LA1RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2352_10 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD0LF_0RB0LA_0LD0RE_---1LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD0RF_0LB0RA_0RD0LE_---1RG_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2352_11 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RD_0RA0LA_0RB0LB_0LE1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0LD_0LA0RA_0LB0RB_0RE1LG_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2352_12 : ~halts (TM_from_str "1RB0LF_0LC---_1LE0LD_0RC0RF_0LF1LD_1RG0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_1RE0RD_0LC0LF_0RF1RD_1LG0RG_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2352_13 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RG1RD_1LE0RA_1LA1LE_0LE1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LC_1LG1LD_1RE0LA_1RA1RE_0RE1RE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2352_14 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LE0RD_1LC---_1RB1RF_1RC0LG_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1RE0LD_1RC---_1LB1LF_1LC0RG_1RE1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2352_15 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LE1LD_1LC---_1RE0RA_1LF1LB_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_1RE1RD_1RC---_1LE0LA_1RF1RB_0LE0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2352_16 : ~halts (TM_from_str "1RB0LF_0LC1LE_0LD1LC_1RE---_1RA0RE_1LF0RG_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RE_0RD1RC_1LE---_1LA0LE_1RF0LG_0RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2352_17 : ~halts (TM_from_str "1RB0LF_0LC1RC_0LE1RD_0RE1RG_1LF0RA_1LA0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LC_0RE1LD_0LE1LG_1RF0LA_1RA0RA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2352_18 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RE_1LE---_0LA1LE_0RD0LG_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LE_1RE---_0RA1RE_0LD0RG_1RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2352_19 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LC_0RE1LA_1LF1RD_1RG0LD_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD1RC_0LE1RA_1RF1LD_1LG0RD_0LE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2352_20 : ~halts (TM_from_str "1RB0LF_0RC0LF_0LD1RD_0RE0RF_1LF1LG_1LB0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RF_0RD1LD_0LE0LF_1RF1RG_1RB0RA_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2352_21 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RA_1LE1LC_1RC0LC_1LF1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0LA_1RE1RC_1LC0RC_1RF1RG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2352_22 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RE_1LE0RG_0LF---_1RA0LA_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LE_1RE0LG_0RF---_1LA0RA_0RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2352_23 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1LG_0LE---_1LF1LE_1RG0LC_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD1RG_0RE---_1RF1RE_1LG0RC_0LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2352_24 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1LG_0LE---_1LF1LE_1RG1RC_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD1RG_0RE---_1RF1RE_1LG1LC_0LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
