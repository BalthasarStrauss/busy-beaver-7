(* CTL7D_2811.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2811) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2811_00 : ~halts (TM_from_str "1RB0LC_0RC1RF_1RD0LE_1LC1RA_1LC0LC_0RG---_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1LD0RE_1RC1LA_1RC0RC_0LG---_0LD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2811_01 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LD_1RE1LA_1LG0LF_0RG0RF_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RD_1LE1RA_1RG0RF_0LG0LF_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2811_02 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LF_0LE1LG_1LC1RF_0RE1LA_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RF_0RE1RG_1RC1LF_0LE1RA_1LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2811_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LA_1LB---_1RC1RF_1RG0RE_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0LD0RA_1RB---_1LC1LF_1LG0LE_0LE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2811_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LE_1RC1LG_1RF1LA_1LC1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RE_1LC1RG_1LF1RA_1RC1LF_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2811_05 : ~halts (TM_from_str "1RB0LC_1LA1LB_0LD---_1LE1LC_1RF1LD_0RA0RG_0RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RB_0RD---_1RE1RC_1LF1RD_0LA0LG_0LG1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2811_06 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD0LA_1LB---_1RC1RF_0RB0RG_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_0LD0RA_1RB---_1LC1LF_0LB0LG_1LC1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2811_07 : ~halts (TM_from_str "1RB0LC_1LA1RA_0LD0LE_1LE---_1LF0LC_0RG0RB_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LA_0RD0RE_1RE---_1RF0RC_0LG0LB_0LF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2811_08 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD0LE_1RB0RA_0LG1LF_0RD0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LC_1LD0RE_1LB0LA_0RG1RF_0LD0RA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2811_09 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA0LA_0RE1RG_1RF1RB_1RB1RF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA0RA_0LE1LG_1LF1LB_1LB1LF_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2811_10 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LA_1RE0RC_1RA0LD_0RG---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0RA_1LE0LC_1LA0RD_0LG---_1LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2811_11 : ~halts (TM_from_str "1RB0LC_1LB0RA_1RD0LD_1RE0LE_1LA1RF_0RG---_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB0LA_1LD0RD_1LE0RE_1RA1LF_0LG---_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2811_12 : ~halts (TM_from_str "1RB0LC_1LC0LE_---0RD_1RF1LE_0LD1LB_1RA0RG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RE_---0LD_1LF1RE_0RD1RB_1LA0LG_1LB0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2811_13 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LA1LD_1LE1LF_1RB1RE_0LG0LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1RA1RD_1RE1RF_1LB1LE_0RG0RC_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2811_14 : ~halts (TM_from_str "1RB0LC_1LC1LE_1RF0RD_---1LA_0LB1LB_0RG0RA_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RE_1LF0LD_---1RA_0RB1RB_0LG0LA_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2811_15 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RF1RB_1LE0LG_1LF1LE_0RA0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1LF1LB_1RE0RG_1RF1RE_0LA0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2811_16 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA0LD_1LE0RC_0LA0LF_1LG1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA0RD_1RE0LC_0RA0RF_1RG1RC_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2811_17 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1LA_1RE1LC_1RB1RF_1RE0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1RA_1LE1RC_1LB1LF_1LE0LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2811_18 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE1RF_1RB0LD_0RA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RA0RC_1LE1LF_1LB0RD_0LA1LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2811_19 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD0LF_0LA0LE_1LA1RE_1LG0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RD0RF_0RA0RE_1RA1LE_1RG0LA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2811_20 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RB_1LG0LE_1LD0RA_0RE0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1LB_1RG0RE_1RD0LA_0LE0RE_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2811_21 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RA_1RF0LE_1LD0LD_0LC0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD1LA_1LF0RE_1RD0RD_0RC0LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2811_22 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0LG_0LE0LD_1LA0RC_0LF0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0RG_0RE0RD_1RA0LC_0RF0LA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2811_23 : ~halts (TM_from_str "1RB0LD_0LC---_1LG1LD_1RE0LE_0RF1LA_1LC1RE_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_1RG1RD_1LE0RE_0LF1RA_1RC1LE_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2811_24 : ~halts (TM_from_str "1RB0LD_0LC---_1LG1LD_1RE0LE_0RF1LA_1LC1RE_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_1RG1RD_1LE0RE_0LF1RA_1RC1LE_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
