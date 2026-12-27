(* CTL7D_6006.v — 20 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6006) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6006_00 : ~halts (TM_from_str "1RB1RF_0RC1LD_0RD---_0RE0LG_1LF1RE_1LA1LB_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RD_0LD---_0LE0RG_1RF1LE_1RA1RB_0RA1RA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6006_01 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LB1RC_1LC1LE_1LG0LA_0LB0RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RD_1RB1LC_1RC1RE_1RG0RA_0RB0LE_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6006_02 : ~halts (TM_from_str "1RB1RF_1LC0LC_0RD1LB_0RD1RE_0RA1RE_1RG0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_0LD1RB_0LD1LE_0LA1LE_1LG0LA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6006_03 : ~halts (TM_from_str "1RB1RF_1LC0LC_0RD1LB_0RE1RE_0RA1RE_1RG0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_0LD1RB_0LE1LE_0LA1LE_1LG0RE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6006_04 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RE0LD_0LB0LA_1RB0RC_0LD0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LE0RD_0RB0RA_1LB0LC_0RD0LG_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6006_05 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RD0LD_1RA1LE_0RB0LC_0RC1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1LD0RD_1LA1RE_0LB0RC_0LC1LG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6006_06 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RE0LD_1LB---_0RA1RE_0RA0LC_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RG_1LE0RD_1RB---_0LA1LE_0LA0RC_0RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6006_07 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RE0LD_0LC1LE_1RA0LC_1RG---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0LE0RD_0RC1RE_1LA0RC_1LG---_0RB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6006_08 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RA_1RG1LE_0RA0LF_1RB0LG_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LA_1LG1RE_0LA0RF_1LB0RG_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6006_09 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD0RA_---0LE_0RE1LB_1RC1LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD0LA_---0RE_0LE1RB_1LC1RG_1LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6006_10 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LB---_1RA0LE_1LA0LG_1RB1LE_0RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_1RB---_1LA0RE_1RA0RG_1LB1RE_0LF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6006_11 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RA_0LE1LD_0RB1LE_1RC0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1LA_0RE1RD_0LB1RE_1LC0LD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6006_12 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1RA_0LE1LD_0RB1LE_1LB0RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1LA_0RE1RD_0LB1RE_1RB0LD_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6006_13 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD0LE_0LD1RA_1LE0RF_0RB1RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD0RE_0RD1LA_1RE0LF_0LB1LC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6006_14 : ~halts (TM_from_str "1RB1RG_0RC1RC_1LD0RD_0LE1LF_1RA0LD_0LA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LC_1RD0LD_0RE1RF_1LA0RD_0RA0RE_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6006_15 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD1RE_0LC1LB_1LF1RB_---1LA_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD1LE_0RC1RB_1RF1LB_---1RA_1RC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6006_16 : ~halts (TM_from_str "1RB1RG_1LC0RF_---1LD_1LE0LD_0RF1LB_1RG1RA_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_---1RD_1RE0RD_0LF1RB_1LG1LA_0RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6006_17 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE1LD_0LB0LD_1RF---_1RA1RB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RE1RD_0RB0RD_1LF---_1LA1LB_1LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6006_18 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RB0LD_0LE0LD_0RF0LA_0RA1RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0LB0RD_0RE0RD_0LF0RA_0LA1LC_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6006_19 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD---_0LG0LE_0RA1LF_1RB1LG_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD---_0RG0RE_0LA1RF_1LB1RG_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
