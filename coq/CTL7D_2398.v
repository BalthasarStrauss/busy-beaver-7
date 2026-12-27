(* CTL7D_2398.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2398) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2398_00 : ~halts (TM_from_str "1RB0LA_0RC0RG_1RD0LG_1LE0RD_0LG0LF_1RC---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_1LD0RG_1RE0LD_0RG0RF_1LC---_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2398_01 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LC1RD_1LE1LA_---1LD_0RB1RG_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_1RC1LD_1RE1RA_---1RD_0LB1LG_1RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2398_02 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RD1LA_1RA0LE_1RF0LF_1RG---_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1LD1RA_1LA0RE_1LF0RF_1LG---_0LC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2398_03 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LE0LD_0LC0RD_0RF1RG_1LA1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RE0RD_0RC0LD_0LF1LG_1RA1LF_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2398_04 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0LD_0RB0LF_0RD0LF_1RD1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RA0RD_0LB0RF_0LD0RF_1LD1RG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2398_05 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0LD_0RE0RB_0LF0RF_1RG0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RA0RD_0LE0LB_0RF0LF_1LG0RC_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2398_06 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LD0LD_1LA1LB_1RF0RA_1RG1RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RD0RD_1RA1RB_1LF0LA_1LG1LD_1RF---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2398_07 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RE0RD_1RC0LE_1LA1RE_0RG---_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1LE0LD_1LC0RE_1RA1LE_0LG---_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2398_08 : ~halts (TM_from_str "1RB0LA_1LC1LA_1RG0LD_1RE0RG_0RF---_1RC0RC_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RA_1LG0RD_1LE0LG_0LF---_1LC0LC_1RA1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2398_09 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RF1LA_1LA0LE_1LA1LB_0RG0RF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LF1RA_1RA0RE_1RA1RB_0LG0LF_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2398_10 : ~halts (TM_from_str "1RB0LA_1LC1RF_1LD0LB_0LE0LF_1LA0RC_0RG0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1RD0RB_0RE0RF_1RA0LC_0LG0LA_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2398_11 : ~halts (TM_from_str "1RB0LA_1LC1RF_1LD0LC_0LE0LD_1RE0RF_1RA0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1RD0RC_0RE0RD_1LE0LF_1LA0LG_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2398_12 : ~halts (TM_from_str "1RB0LA_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA0LG_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2398_13 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RC_1LE1LA_1LC1LF_1RF0RG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD0LC_1RE1RA_1RC1RF_1LF0LG_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2398_14 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RG_0RF1LE_0LD1LD_1LG0LB_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD0LG_0LF1RE_0RD1RD_1RG0RB_1RB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2398_15 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0LG_1RE0RC_1RF1LA_1LC1RB_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD0RG_1LE0LC_1LF1RA_1RC1LB_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2398_16 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0RC_1LE0LF_1LF1LE_1RA1LG_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD0LC_1RE0RF_1RF1RE_1LA1RG_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2398_17 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD0LE_0RE0RA_1LF1LE_1LA1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD0RE_0LE0LA_1RF1RE_1RA1RB_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2398_18 : ~halts (TM_from_str "1RB0LA_1RC1LF_0RD---_1LC0RE_1LE1RF_0RG0LB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_0LD---_1RC0LE_1RE1LF_0LG0RB_1LA1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2398_19 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LD0RF_1RG0LE_---0LF_1LA1LB_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RD0LF_1LG0RE_---0RF_1RA1RB_1LB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2398_20 : ~halts (TM_from_str "1RB0LA_1RC1RG_0RD1RA_1LE0RF_0LF0RD_0LA0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_0LD1LA_1RE0LF_0RF0LD_0RA0RE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2398_21 : ~halts (TM_from_str "1RB0LB_0RC0LD_0RD0LC_0LE0RF_1LF---_0LA1LG_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RD_0LD0RC_0RE0LF_1RF---_0RA1RG_1LD1RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2398_22 : ~halts (TM_from_str "1RB0LB_0RC0LF_0RD0RE_1LE0RG_0LF0LG_0LA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RF_0LD0LE_1RE0LG_0RF0RG_0RA0RE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2398_23 : ~halts (TM_from_str "1RB0LB_0RC1RG_0RD0LF_0LE1RA_1LF---_1LC0LC_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LG_0LD0RF_0RE1LA_1RF---_1RC0RC_0LF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2398_24 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LF1LD_1LE---_0RF0LG_1LC1RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RF1RD_1RE---_0LF0RG_1RC1LG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
