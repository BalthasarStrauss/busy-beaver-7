(* CTL7D_2035.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2035) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2035_00 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RF0LD_1LE0LD_0RE0LB_1LC0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LF0RD_1RE0RD_0LE0RB_1RC0LA_1LB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2035_01 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RF0LD_1LE0LD_0RE0LB_1LD0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LF0RD_1RE0RD_0LE0RB_1RD0LA_1LB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2035_02 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RF0RD_1RA0LE_0LB1LE_1LE1RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LF0LD_1LA0RE_0RB1RE_1RE1LC_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2035_03 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RF1LD_0LE1LC_1LA1LB_---0RA_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LF1RD_0RE1RC_1RA1RB_---0LA_0RD0RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2035_04 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RG1LD_0LE1LF_1RA1LD_0RB1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LG1RD_0RE1RF_1LA1RD_0LB1RE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2035_05 : ~halts (TM_from_str "1RB1RG_1LC0RD_---0LD_1LE0LA_1LF0RG_1RD1LB_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_---0RD_1RE0RA_1RF0LG_1LD1RB_0LA1LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2035_06 : ~halts (TM_from_str "1RB1RG_1LC0RD_---0LD_1RE0LE_1RF1LC_0LA0LB_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_---0RD_1LE0RE_1LF1RC_0RA0RB_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2035_07 : ~halts (TM_from_str "1RB1RG_1LC0RD_---0LD_1RE0LE_1RF1LC_1LG0LB_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_---0RD_1LE0RE_1LF1RC_1RG0RB_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2035_08 : ~halts (TM_from_str "1RB1RG_1LC0RD_---1LD_1LE1RA_1LF1LA_1RD0LE_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_---1RD_1RE1LA_1RF1RA_1LD0RE_0LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2035_09 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LA1LD_1RE0LC_1RF0RB_0LD---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0RA1RD_1LE0RC_1LF0LB_0RD---_1LA1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2035_10 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LD0LB_1RE0LD_0RF0RA_0LF0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0RD0RB_1LE0RD_0LF0LA_0RF0RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2035_11 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LD0LC_0RE0LB_1RF1LF_0RA0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0RD0RC_0LE0RB_1LF1RF_0LA0LD_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2035_12 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LD0LC_0RE0LB_1RF1RA_0RA0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0RD0RC_0LE0RB_1LF1LA_0LA0LD_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2035_13 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LD0LC_0RE0LB_1RF1RA_0RA0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0RD0RC_0LE0RB_1LF1LA_0LA0LD_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2035_14 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LD0LC_0RE0LB_1RF1RG_0RA0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0RD0RC_0LE0RB_1LF1LG_0LA0LD_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2035_15 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LD0LC_1LA1LE_0LD0LF_0RG0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0RD0RC_1RA1RE_0RD0RF_0LG0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2035_16 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LD0LC_1RE1LD_0RF1RA_0RG---_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0RD0RC_1LE1RD_0LF1LA_0LG---_0RB0RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2035_17 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LD1LC_0RE0LA_1RF0LB_1RA1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0RD1RC_0LE0RA_1LF0RB_1LA1LE_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2035_18 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LE1LD_1RE0RF_0RA0LF_1LC1RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0RE1RD_1LE0LF_0LA0RF_1RC1LC_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2035_19 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LF1RD_0RF1LE_0RG1LC_1RA0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0RF1LD_0LF1RE_0LG1RC_1LA0RC_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2035_20 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RA1LA_---0LE_1LF0LF_0RG1LE_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0LA1RA_---0RE_1RF0RF_0LG1RE_0RE1LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2035_21 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RD1RC_1LE0RE_0LF0RG_1RA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0LD1LC_1RE0LE_0RF0LG_1LA0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2035_22 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RF0LD_1RA1LE_1LB0LA_---0RA_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0LF0RD_1LA1RE_1RB0RA_---0LA_0LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2035_23 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RF0LD_1RE0LD_0LE1LB_1RB1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0LF0RD_1LE0RD_0RE1RB_1LB1LA_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2035_24 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RF0LD_1RE0LE_1LB0LD_1RB1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0LF0RD_1LE0RE_1RB0RD_1LB1LA_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
