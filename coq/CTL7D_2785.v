(* CTL7D_2785.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2785) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2785_00 : ~halts (TM_from_str "1RB0RC_1LA1LC_1LD1RD_1LE0RA_1LF0LE_0LB0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RC_1RD1LD_1RE0LA_1RF0RE_0RB0RG_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2785_01 : ~halts (TM_from_str "1RB0RC_1LA1LD_---0RB_1LB0LE_1RF0LF_0RG0LC_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RD_---0LB_1RB0RE_1LF0RF_0LG0RC_1RB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2785_02 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RA0LD_1RE0LB_0LB0RG_1RA0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LA0RD_1LE0RB_0RB0LG_1LA0LD_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2785_03 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE1LD_0LC1LG_0RA0LB_0LA1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE1RD_0RC1RG_0LA0RB_0RA1LB_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2785_04 : ~halts (TM_from_str "1RB0RC_1LC0RC_1LG1RD_0RC1LE_---0LF_1RC0LD_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1RG1LD_0LC1RE_---0RF_1LC0RD_0RA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2785_05 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RA0LD_1LC0LE_1LF0LB_---0LG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LA0RD_1RC0RE_1RF0RB_---0RG_1LC1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2785_06 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RD0RD_0LE1LD_1RF0LF_0RB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1LD0LD_0RE1RD_1LF0RF_0LB1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2785_07 : ~halts (TM_from_str "1RB0RC_1LC1LB_0RE1LD_1RE0LG_1LD1RF_0RA1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RB_0LE1RD_1LE0RG_1RD1LF_0LA1LE_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2785_08 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RE0LD_1LB0LG_1RA1RF_---0LC_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RB_1LE0RD_1RB0RG_1LA1LF_---0RC_1RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2785_09 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RD0LC_1LE0RB_0LF0LE_1LG0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LD0RC_1RE0LB_0RF0RE_1RG0RA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2785_10 : ~halts (TM_from_str "1RB0RC_1RC0RG_1LD0LF_1RE1RD_1RF0RA_1LC0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LG_1RD0RF_1LE1LD_1LF0LA_1RC0RC_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2785_11 : ~halts (TM_from_str "1RB0RC_1RC1RA_1LD0LF_1LE0LE_1RB1LA_1LE0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LA_1RD0RF_1RE0RE_1LB1RA_1RE0RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2785_12 : ~halts (TM_from_str "1RB0RD_0LC0RG_1LE1LD_1LC1RA_0LF1LE_1RF0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LG_1RE1RD_1RC1LA_0RF1RE_1LF0RD_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2785_13 : ~halts (TM_from_str "1RB0RD_0LC1RB_1LD1LC_1RE0LB_0LC0RF_0RG1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LB_1RD1RC_1LE0RB_0RC0LF_0LG1LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2785_14 : ~halts (TM_from_str "1RB0RD_0LC1RB_1LD1LC_1RE0LB_1LB0RF_1RG1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LB_1RD1RC_1LE0RB_1RB0LF_1LG1LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2785_15 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD0RA_1LE0LG_0LA1LF_0LD0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LB_1RD0LA_1RE0RG_0RA1RF_0RD0RA_0LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2785_16 : ~halts (TM_from_str "1RB0RD_0RC1LB_0LD1LG_0RE0LB_1RF---_1LC1RA_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RB_0RD1RG_0LE0RB_1LF---_1RC1LA_1RC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2785_17 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LF_---0RE_1RF1RC_1RC0LG_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RF_---0LE_1LF1LC_1LC0RG_0RC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2785_18 : ~halts (TM_from_str "1RB0RD_1LC0LD_1RE0LD_1LB1LC_1RG0RF_1RA0RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RD_1LE0RD_1RB1RC_1LG0LF_1LA0LC_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2785_19 : ~halts (TM_from_str "1RB0RD_1LC0RA_0LD0LC_1RE1LC_0RF1RG_1LA0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_0RD0RC_1LE1RC_0LF1LG_1RA0RD_0RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2785_20 : ~halts (TM_from_str "1RB0RD_1LC0RB_0LC1RA_1LD0LE_1LA1LF_---0LG_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LB_0RC1LA_1RD0RE_1RA1RF_---0RG_1LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2785_21 : ~halts (TM_from_str "1RB0RD_1LC0RB_0LF1LD_0LE1LG_1RF0LC_0RA1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LB_0RF1RD_0RE1RG_1LF0RC_0LA1RE_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2785_22 : ~halts (TM_from_str "1RB0RD_1LC0RC_---1RD_0RE1RD_0RF0LG_1LG1RA_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_---1LD_0LE1LD_0LF0RG_1RG1LA_0RE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2785_23 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LA1LD_0LC0LF_0LF0RG_0RB---_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RA1RD_0RC0RF_0RF0LG_0LB---_0RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2785_24 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_1RF1RG_1LF1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_1LF1LG_1RF1LA_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
