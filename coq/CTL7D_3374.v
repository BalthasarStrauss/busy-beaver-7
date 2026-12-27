(* CTL7D_3374.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3374) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3374_00 : ~halts (TM_from_str "1RB1RD_1LC0LE_---1RA_1LB1RF_0LA1LE_0LF1RG_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_---1LA_1RB1LF_0RA1RE_0RF1LG_0LC1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3374_01 : ~halts (TM_from_str "1RB1RD_1LC0LE_---1RA_1LB1RF_0LA1LE_0RC1RG_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_---1LA_1RB1LF_0RA1RE_0LC1LG_0LC1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3374_02 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA1LB_1RE0RA_0RF1RG_1RA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA1RB_1LE0LA_0LF1LG_1LA0RA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3374_03 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RD1LB_0RG0RE_0RA1RE_1LB1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1LD1RB_0LG0LE_0LA1LE_1RB1RF_---0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3374_04 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD0LC_1RB1LE_1LC0LF_1LA0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD0RC_1LB1RE_1RC0RF_1RA0RG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3374_05 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LE0LD_0LB0LC_1RA1LG_1RA---_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RE0RD_0RB0RC_1LA1RG_1LA---_0LD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3374_06 : ~halts (TM_from_str "1RB1RD_1LC0RG_---1RA_1LE0LC_1RF1LF_0LA0LE_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_---1LA_1RE0RC_1LF1RF_0RA0RE_1LC1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3374_07 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LD0LB_1RE0RG_0RF---_1RB0LD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_0RD0RB_1LE0LG_0LF---_1LB0RD_1RB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3374_08 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RD0LB_0RA1RE_0RF1RF_0RG1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LD0RB_0LA1LE_0LF1LF_0LG1LD_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3374_09 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LD1LD_1LE0LC_0LF0RG_1RD---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0RD1RD_1RE0RC_0RF0LG_1LD---_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3374_10 : ~halts (TM_from_str "1RB1RD_1LC1RG_---0RD_1LF1RE_0LF0RA_1LA1LE_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_---0LD_1RF1LE_0RF0LA_1RA1RE_1LC1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3374_11 : ~halts (TM_from_str "1RB1RD_1RC0LA_0LA1RG_1LE1LC_0LB1LF_1LB0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_0RA1LG_1RE1RC_0RB1RF_1RB0RE_---0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3374_12 : ~halts (TM_from_str "1RB1RD_1RC0LB_1LA0LE_1RF1LE_1LC1LD_---1RG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RB_1RA0RE_1LF1RE_1RC1RD_---1LG_1LA0LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3374_13 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB1RG_0RA1LE_0LF0RA_0LD0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RD_1RB1LG_0LA1RE_0RF0LA_0RD0RB_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3374_14 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LD0RA_0LG1LB_1LF1LB_1LA1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_0RD0LA_0RG1RB_1RF1RB_1RA1RC_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3374_15 : ~halts (TM_from_str "1RB1RD_1RC1LB_0RD0LF_1LE1RG_1LF---_1LC0LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_0LD0RF_1RE1LG_1RF---_1RC0RC_1LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3374_16 : ~halts (TM_from_str "1RB1RE_0LB0RC_1LD---_1RA1RG_1LF0RD_1RG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB0LC_1RD---_1LA1LG_1RF0LD_1LG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3374_17 : ~halts (TM_from_str "1RB1RE_0LC1RC_1RA1LD_1LE0RC_1LF0LD_0LG0RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LC_1LA1RD_1RE0LC_1RF0RD_0RG0LC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3374_18 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD0RA_1LE0LC_1RG0RF_1RD1LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RB_1RD0LA_1RE0RC_1LG0LF_1LD1RC_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3374_19 : ~halts (TM_from_str "1RB1RE_0RC0RC_1LC1LD_0RA0LF_1RA0LE_---1LG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LC_1RC1RD_0LA0RF_1LA0RE_---1RG_0RD1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3374_20 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD0RG_1LE1LC_0RF0LC_---1RC_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RE_1RD0LG_1RE1RC_0LF0RC_---1LC_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3374_21 : ~halts (TM_from_str "1RB1RE_1LC---_0RA0LD_1LE1LF_1RC1LG_1LC1LD_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0LA0RD_1RE1RF_1LC1RG_1RC1RD_1RF0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3374_22 : ~halts (TM_from_str "1RB1RE_1LC---_1RE1LD_0LC0RF_0RA0LD_1RG1RG_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LE1RD_0RC0LF_0LA0RD_1LG1LG_0RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3374_23 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF0RG_1RA1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF0LG_1LA1LA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3374_24 : ~halts (TM_from_str "1RB1RE_1LC0LE_1RD0LB_1RA0RB_1RF1LB_1RG---_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RE_1LD0RB_1LA0LB_1LF1RB_1LG---_0LC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
