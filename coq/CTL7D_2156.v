(* CTL7D_2156.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2156) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2156_00 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RG_1LA0LE_---1LC_0LA1LF_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LG_1RA0RE_---1RC_0RA1RF_1LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2156_01 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RG_1RE1LD_1RA0RB_1LB0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LG_1LE1RD_1LA0LB_1RB0RD_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2156_02 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RG_1RF0LE_---1LC_0LA1LF_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LG_1LF0RE_---1RC_0RA1RF_1LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2156_03 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD1LA_---1LE_1RG1LF_1LE0LC_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD1RA_---1RE_1LG1RF_1RE0RC_0RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2156_04 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD1RB_---1LE_1RF0LB_1LD1LA_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD1LB_---1RE_1LF0RB_1RD1RA_0RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2156_05 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD---_1LE1RE_1RA1LF_1LE0LE_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD---_1RE1LE_1LA1RF_1RE0RE_1RG0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2156_06 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD0RA_0LE1RB_1RG1LF_1RB0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD0LA_0RE1LB_1LG1RF_1LB0RE_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2156_07 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD0RA_0RE1RE_1LE1RB_0RC0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD0LA_0LE1LE_1RE1LB_0LC0RB_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2156_08 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1LC_1LE0RA_1RB1LE_0LE1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD1RC_1RE0LA_1LB1RE_0RE1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2156_09 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1RA_0RE0LA_1LF1LF_1LB0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD1LA_0LE0RA_1RF1RF_1RB0RE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2156_10 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1RA_0RE0LC_1LF1LF_1LB0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD1LA_0LE0RC_1RF1RF_1RB0RE_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2156_11 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1RA_0RE0RB_1LF1LF_1LB0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD1LA_0LE0LB_1RF1RF_1RB0RE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2156_12 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1RA_1LE---_1RF1LE_0RA1LG_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD1LA_1RE---_1LF1RE_0LA1RG_0LG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2156_13 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1RA_1RE0RB_1LF1LF_1LB0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD1LA_1LE0LB_1RF1RF_1RB0RE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2156_14 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1RC_1RE0RA_1LB0LD_1LE1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD1LC_1LE0LA_1RB0RD_1RE1RF_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2156_15 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1RE_1LE1LA_---1LF_1LC0LB_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD1LE_1RE1RA_---1RF_1RC0RB_0LC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2156_16 : ~halts (TM_from_str "1RB1RG_1RC0LG_0LD1RA_---0LE_0LF1LE_1RA1LB_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RG_0RD1LA_---0RE_0RF1RE_1LA1RB_1RD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2156_17 : ~halts (TM_from_str "1RB1RG_1RC0LG_0LD1RF_1RA1LE_1LB0LC_0RA---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RG_0RD1LF_1LA1RE_1RB0RC_0LA---_0RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2156_18 : ~halts (TM_from_str "1RB1RG_1RC0LG_0LD1RF_1RA1LE_1LB0LC_1LA---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RG_0RD1LF_1LA1RE_1RB0RC_1RA---_0RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2156_19 : ~halts (TM_from_str "1RB1RG_1RC0LG_1LD0RA_---1LE_0LF0LB_1RB1LC_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RG_1RD0LA_---1RE_0RF0RB_1LB1RC_1RE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2156_20 : ~halts (TM_from_str "1RB1RG_1RC0LG_1LD1RA_---0LE_0LF1LE_1RA1LB_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RG_1RD1LA_---0RE_0RF1RE_1LA1RB_0RD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2156_21 : ~halts (TM_from_str "1RB1RG_1RC0LG_1RD0RF_1RE0RG_1LF---_1RA1LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RG_1LD0LF_1LE0LG_1RF---_1LA1RG_1LB0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2156_22 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1LC_1LE0RC_0RF1LD_---1LA_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_0RD1RC_1RE0LC_0LF1RD_---1RA_0LE0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2156_23 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1LC_1LE0RC_1RF1LD_---0RA_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_0RD1RC_1RE0LC_1LF1RD_---0LA_0LE0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2156_24 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD0LG_1RE0LF_0RF---_0LG1RA_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_0LD0RG_1LE0RF_0LF---_0RG1LA_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
