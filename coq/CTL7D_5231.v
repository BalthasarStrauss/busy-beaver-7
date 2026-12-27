(* CTL7D_5231.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5231) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5231_00 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RD_1RB1LE_---1RF_0LA0LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LD_1LB1RE_---1LF_0RA0RG_0RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5231_01 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RD_1RB1LE_---1RF_0LA0LG_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LD_1LB1RE_---1LF_0RA0RG_1LF1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5231_02 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RF_0LA0LE_0LF1LD_1RB0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LF_0RA0RE_0RF1RD_1LB0LG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5231_03 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RF_0LA0LE_0LG1LD_1RB---_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LF_0RA0RE_0RG1RD_1LB---_0RD0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5231_04 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RF_0LF0LE_0LA1LD_1RB0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LF_0RF0RE_0RA1RD_1LB0LG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5231_05 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RF_1RF0LE_1RD1LD_1RB1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LF_1LF0RE_1LD1RD_1LB1RG_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5231_06 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_1LF0LE_1RD1LD_0RA1RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_1RF0RE_1LD1RD_0LA1LA_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5231_07 : ~halts (TM_from_str "1RB0LB_0LC0LA_1RD1RC_1LE1RF_1RB0LA_0RF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RA_1LD1LC_1RE1LF_1LB0RA_0LF1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5231_08 : ~halts (TM_from_str "1RB0LB_0LC0LF_1LE0RD_1RC0RG_1LA1LC_---1LD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RF_1RE0LD_1LC0LG_1RA1RC_---1RD_1LB0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5231_09 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD1RG_1LA1LE_1LF1LE_1LA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1LD1LG_1RA1RE_1RF1RE_1RA0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5231_10 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD0RE_1LE0LG_1RC1RF_0RC0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD0LE_1RE0RG_1LC1LF_0LC0RA_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5231_11 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD0RG_1LA1LE_1LF1LE_1LD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1LD0LG_1RA1RE_1RF1RE_1RD0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5231_12 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0RA_0RE0LA_1RC1RF_0RA1LG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC---_1RD0LA_0LE0RA_1LC1LF_0LA1RG_0LD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5231_13 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0RA_0RE0LA_1RC1RF_0RA1RG_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC---_1RD0LA_0LE0RA_1LC1LF_0LA1LG_1RF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5231_14 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LA1RD_0LE1RE_1LF1RG_0LA0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_0RA1LD_0RE1LE_1RF1LG_0RA0RB_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5231_15 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LD0LC_1RE0LG_0RF0RD_1RA0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RD0RC_1LE0RG_0LF0LD_1LA0RC_1RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5231_16 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RE0LD_0RC0LG_1LF0RF_1LA0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LE0RD_0LC0RG_1RF0LF_1RA0RB_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5231_17 : ~halts (TM_from_str "1RB0LB_1LC1LD_1LE0RB_0RA1RG_0RF0LB_1RC1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RD_1RE0LB_0LA1LG_0LF0RB_1LC1LD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5231_18 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LA0LD_0LC0LG_0RB1LF_1RB0RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RA0RD_0RC0RG_0LB1RF_1LB0LB_0RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5231_19 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LA1LD_0RA1LB_0LG0RF_1RE0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RA1RD_0LA1RB_0RG0LF_1LE0RD_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5231_20 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD1LE_---1LC_1LF0RF_1LG1LA_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LE_0RD1RE_---1RC_1RF0LF_1RG1RA_0RA1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5231_21 : ~halts (TM_from_str "1RB0LC_0LA1LB_1RD0LE_1RE0RB_0RF0LG_1LA0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RB_1LD0RE_1LE0LB_0LF0RG_1RA0LE_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5231_22 : ~halts (TM_from_str "1RB0LC_0LA1LB_1RD0LG_1RE0RB_0RF---_1LA0RG_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RB_1LD0RG_1LE0LB_0LF---_1RA0LG_0LF1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5231_23 : ~halts (TM_from_str "1RB0LC_0LA1LF_1RD0RB_1RE0RC_1LF0RG_0LC0LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RF_1LD0LB_1LE0LC_1RF0LG_0RC0RB_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5231_24 : ~halts (TM_from_str "1RB0LC_0RC0RA_1RD0LF_1RE1RA_1LA1RG_1LA0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1LD0RF_1LE1LA_1RA1LG_1RA0RC_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
