(* CTL7D_1425.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1425) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1425_00 : ~halts (TM_from_str "1RB1RC_0LA0RA_1RD---_1RE1RD_1LF0RG_1RB0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LA_1LD---_1LE1LD_1RF0LG_1LB0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1425_01 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD0RB_1LB0LE_1LE1LF_0LG---_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LC_0LD0LB_1RB0RE_1RE1RF_0RG---_0LA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1425_02 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD0RB_1LB0LE_1LE1LF_0LG---_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LC_0LD0LB_1RB0RE_1RE1RF_0RG---_0LG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1425_03 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD1RD_0LE1RB_1RF---_1LG0LF_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LC_0LD1LD_0RE1LB_1LF---_1RG0RF_1RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1425_04 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD1RD_1LE1RB_0LF---_1LG0LF_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LC_0LD1LD_1RE1LB_0RF---_1RG0RF_1RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1425_05 : ~halts (TM_from_str "1RB1RC_0LA0RC_1LD0RE_---1LE_0LF1RG_1RA0LE_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LC_1RD0LE_---1RE_0RF1LG_1LA0RE_0LF1RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1425_06 : ~halts (TM_from_str "1RB1RC_0LA0RE_0RD0RG_1LE0LF_1RF0LD_1RA1LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LE_0LD0LG_1RE0RF_1LF0RD_1LA1RD_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1425_07 : ~halts (TM_from_str "1RB1RC_0LA0RE_0RD0RG_1LE0LF_1RF0LD_1RA1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LE_0LD0LG_1RE0RF_1LF0RD_1LA1RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1425_08 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD0LE_1RA1LC_0LB1LB_0RG1RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LF_1RD0RE_1LA1RC_0RB1RB_0LG1LD_1LF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1425_09 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD0LE_1RA1LC_1LC0RD_0LE1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LF_1RD0RE_1LA1RC_1RC0LD_0RE1LG_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1425_10 : ~halts (TM_from_str "1RB1RC_0LA0RF_1RD---_0RE0RA_1RF0LF_1LE0LG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LF_1LD---_0LE0LA_1LF0RF_1RE0RG_1RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1425_11 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD1RB_1LE1RF_0LF0LA_1LA0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LG_0LD1LB_1RE1LF_0RF0RA_1RA0RE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1425_12 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD1RD_1LE1RA_0RC0LF_0LE0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LG_0LD1LD_1RE1LA_0LC0RF_0RE0RD_1LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1425_13 : ~halts (TM_from_str "1RB1RC_0LA0RG_1LD0LD_1RE0LC_1RA0RF_1RE0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LG_1RD0RD_1LE0RC_1LA0LF_1LE0RF_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1425_14 : ~halts (TM_from_str "1RB1RC_0LA0RG_1LD1RC_1RF1LE_1LC0LD_1LC0RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LG_1RD1LC_1LF1RE_1RC0RD_1RC0LB_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1425_15 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD---_1LE0RA_0LF0LE_0LG0RC_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LG_1LD---_1RE0LA_0RF0RE_0RG0LC_1RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1425_16 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD1LC_1LE0RA_0LF0LE_1LC0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LG_1LD1RC_1RE0LA_0RF0RE_1RC0RD_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1425_17 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RA_1LE1LD_1RC1LF_0LD0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0LA_1RE1RD_1LC1RF_0RD0RG_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1425_18 : ~halts (TM_from_str "1RB1RC_0LA1LD_1RD---_1RE0LF_1RF0RA_0LB1LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RD_1LD---_1LE0RF_1LF0LA_0RB1RG_1RF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1425_19 : ~halts (TM_from_str "1RB1RC_0LA1LF_1RD1RG_1LE0LC_0LF0LE_1RF1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RF_1LD1LG_1RE0RC_0RF0RE_1LF1RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1425_20 : ~halts (TM_from_str "1RB1RC_0LA1LG_0LD0LF_1RD0RE_1LC1RE_---0LG_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RG_0RD0RF_1LD0LE_1RC1LE_---0RG_0RB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1425_21 : ~halts (TM_from_str "1RB1RC_0LA1RC_1LD1RF_---1LE_1LF0LA_1RA1LG_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LC_1RD1LF_---1RE_1RF0RA_1LA1RG_0RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1425_22 : ~halts (TM_from_str "1RB1RC_0LA1RD_0RD---_1LE0LG_1RB0LF_1RA0LE_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LD_0LD---_1RE0RG_1LB0RF_1LA0RE_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1425_23 : ~halts (TM_from_str "1RB1RC_0LA1RD_0RD---_1LE0LG_1RB0LF_1RA0LE_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LD_0LD---_1RE0RG_1LB0RF_1LA0RE_1LC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1425_24 : ~halts (TM_from_str "1RB1RC_0LA1RD_1LB1RC_---1LE_1RF0LE_0RG0RA_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LD_1RB1LC_---1RE_1LF0RE_0LG0LA_0LC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
