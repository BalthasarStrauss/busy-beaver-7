(* CTL7D_2978.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2978) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2978_00 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LA1LD_1LC0RF_1RB0LG_---1LC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1RA1RD_1RC0LF_1LB0RG_---1RC_1RA0RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2978_01 : ~halts (TM_from_str "1RB1LE_1LC0RB_1RD0LC_1LA1RA_0LF0LE_1RG0RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LB_1LD0RC_1RA1LA_0RF0RE_1LG0LD_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2978_02 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_1LF0LG_0RC0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_1RF0RG_0LC0RA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2978_03 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_0RA0RE_0LF1LG_0RA0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_0LA0LE_0RF1RG_0LA0RC_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2978_04 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1LA1RD_1LF1LG_1RB1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RC_1RA1LD_1RF1RG_1LB1LE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2978_05 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RB1LD_1LE1LG_1RF0LF_1RC0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1LB1RD_1RE1RG_1LF0RF_1LC0LA_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2978_06 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RE1LD_0RB1LG_0LF1LE_1RD0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1LE1RD_0LB1RG_0RF1RE_1LD0RD_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2978_07 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RG1LD_0LE---_1LA1LB_0RG1RB_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0LG1RD_0RE---_1RA1RB_0LG1LB_1RE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2978_08 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LD0LB_0RA1LG_1RB1RC_1LB0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1RD0RB_0LA1RG_1LB1LC_1RB0LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2978_09 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RD0LB_---1LA_1RF0LG_1LB0RA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1LD0RB_---1RA_1LF0RG_1RB0LA_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2978_10 : ~halts (TM_from_str "1RB1LE_1LC1RB_0RE0LD_0LC1LD_1RF0LG_0RA1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_0LE0RD_0RC1RD_1LF0RG_0LA1LE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2978_11 : ~halts (TM_from_str "1RB1LE_1LC1RD_0RD1RC_1LA1RF_0LA1LA_0RG0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0LD1LC_1RA1LF_0RA1RA_0LG0LA_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2978_12 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RE_1RF0LA_0LB0LD_1RG0RC_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LE_1LF0RA_0RB0RD_1LG0LC_1RF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2978_13 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD---_1RE0RG_1LF0LG_0LB0RA_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1LD---_1LE0LG_1RF0RG_0RB0LA_0LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2978_14 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD0RF_1LE1LD_0LA0LB_0LD0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD0LF_1RE1RD_0RA0RB_0RD0LG_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2978_15 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RB_1LA0LD_1RF0LA_1LG0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1LB_1RA0RD_1LF0RA_1RG0RF_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2978_16 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD0RG_---0LA_1LF0RA_0RD1LA_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD0LG_---0RA_1RF0LA_0LD1RA_0LD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2978_17 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0LE_1RF0RA_0LC0LC_0RC0RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD0RE_1LF0LA_0RC0RC_0LC0LD_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2978_18 : ~halts (TM_from_str "1RB1LE_1RC1RA_1LD0RB_0LG0RA_0LF0LC_1LA1RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_1RD0LB_0RG0LA_0RF0RC_1RA1LC_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2978_19 : ~halts (TM_from_str "1RB1LE_1RC1RB_0RD0LF_1LE1RG_1LA0LE_0LC0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_0LD0RF_1RE1LG_1RA0RE_0RC0RF_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2978_20 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0LG_1LF1RA_1RG1LD_0RA0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0RG_1RF1LA_1LG1RD_0LA0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2978_21 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0RF_1RA0LE_1LB1LA_0RG0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD0LF_1LA0RE_1RB1RA_0LG0RA_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2978_22 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD1RB_0RG0LA_0LB0LD_0RD---_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD1LB_0LG0RA_0RB0RD_0LD---_1LG1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2978_23 : ~halts (TM_from_str "1RB1LE_1RC1RG_0LD0RF_1LF1LE_0LD1LD_1LA0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_0RD0LF_1RF1RE_0RD1RD_1RA0LA_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2978_24 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RE_1LA1LA_1RF0LD_1RC0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0LE_1RA1RA_1LF0RD_1LC0RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
