(* CTL7D_2945.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2945) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2945_00 : ~halts (TM_from_str "1RB1RA_0LC1RF_0LD1LC_0LE0RC_1RF1LD_0RA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LF_0RD1RC_0RE0LC_1LF1RD_0LA1LG_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2945_01 : ~halts (TM_from_str "1RB1RA_0RC0LB_1LD1RG_1LE---_1RA0LF_0RD0LE_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RB_1RD1LG_1RE---_1LA0RF_0LD0RE_1LF1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2945_02 : ~halts (TM_from_str "1RB1RA_1LB1LC_0RA1LD_1RF0LE_0LD0LG_0RD1LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_0LA1RD_1LF0RE_0RD0RG_0LD1RB_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2945_03 : ~halts (TM_from_str "1RB1RA_1LC0RD_0LD1LB_1RE0LC_0RF---_0RC0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_0RD1RB_1LE0RC_0LF---_0LC0LG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2945_04 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LE1LD_0RE0LC_0RF1LC_0RB1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RE1RD_0LE0RC_0LF1RC_0LB1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2945_05 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1LA0LC_1RF0RG_1RA0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LD0RD_1RA0RC_1LF0LG_1LA0RA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2945_06 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1LA0LC_1RF1RG_0LE0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LD0RD_1RA0RC_1LF1LG_0RE0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2945_07 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LG0LD_0RE0LC_0RB---_1RA1RD_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0RG0RD_0LE0RC_0LB---_1LA1LD_1RA1LG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2945_08 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LA1LD_0LE0LD_1LF1LB_1RG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1RA1RD_0RE0RD_1RF1RB_1LG0RE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2945_09 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RB0LD_1RE0LC_1RF0RF_1RA0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1LB0RD_1LE0RC_1LF0LF_1LA0RB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2945_10 : ~halts (TM_from_str "1RB1RA_1LC1LG_1LD0LC_0RE0LC_1RF1RD_1RA1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_1RD0RC_0LE0RC_1LF1LD_1LA1RF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2945_11 : ~halts (TM_from_str "1RB1RA_1LC1RE_0LD0LD_0LE0LG_0RF0RC_1RA---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0RD0RD_0RE0RG_0LF0LC_1LA---_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2945_12 : ~halts (TM_from_str "1RB1RA_1LC1RE_0LE0LD_1LC0RF_0RA0LE_1RG0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0RE0RD_1RC0LF_0LA0RE_1LG0LC_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2945_13 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD1LF_1LG1LE_1LB0LE_0LC1LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LA_1RD1RF_1RG1RE_1RB0RE_0RC1RF_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2945_14 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0RF_1LF0LE_1LD1LD_1RA0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD0LF_1RF0RE_1RD1RD_1LA0RD_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2945_15 : ~halts (TM_from_str "1RB1RA_1RC1RB_1RD0LF_1RE0RC_1LF1RG_1LC0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LB_1LD0RF_1LE0LC_1RF1LG_1RC0RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2945_16 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD0LC_0RB0LE_---1RD_1LF1LG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LF_1RD0RC_0LB0RE_---1LD_1RF1RG_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2945_17 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD1RE_1LB0LA_1RF0RD_1LG0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD1LE_1RB0RA_1LF0LD_1RG0LG_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2945_18 : ~halts (TM_from_str "1RB1RB_0RC0LF_1RD1RC_1LE1RG_0LF1LD_0RB0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RF_1LD1LC_1RE1LG_0RF1RD_0LB0RE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2945_19 : ~halts (TM_from_str "1RB1RB_0RC0RE_1LD1RF_1RB0LG_1LF1RA_0LG---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LE_1RD1LF_1LB0RG_1RF1LA_0RG---_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2945_20 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD0RG_1LE0LE_1RB0LD_1LF0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD0LG_1RE0RE_1LB0RD_1RF0LA_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2945_21 : ~halts (TM_from_str "1RB1RB_1LC0LF_---1RD_1LE1LD_1RF0LB_0RA0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RF_---1LD_1RE1RD_1LF0RB_0LA0LG_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2945_22 : ~halts (TM_from_str "1RB1RB_1RC1RD_1RD0RD_1LE0LG_1RB0LF_1RA0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LD_1LD0LD_1RE0RG_1LB0RF_1LA0RE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2945_23 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD1LE_1LA0LC_1LC0RC_0RG0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD1RE_1RA0RC_1RC0LC_0LG0LA_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2945_24 : ~halts (TM_from_str "1RB1RC_0LA1RE_1RD---_1RE1RD_1LF0RA_1RC0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LE_1LD---_1LE1LD_1RF0LA_1LC0RG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
