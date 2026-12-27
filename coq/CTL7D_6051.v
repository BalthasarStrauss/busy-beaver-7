(* CTL7D_6051.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6051) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6051_00 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LC0LD_0LD1RA_1LE0RA_0RG0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1RC0RD_0RD1LA_1RE0LA_0LG0RF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6051_01 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LD1RD_---0RE_1LF0LA_1LE1RB_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_0RD1LD_---0LE_1RF0RA_1RE1LB_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6051_02 : ~halts (TM_from_str "1RB0RF_1RC1LG_0LD0LB_1RE1LC_0LA1RD_0RE---_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RG_0RD0RB_1LE1RC_0RA1LD_0LE---_0LF0RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6051_03 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1RE_0RA0LE_1LD1LE_1RG1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD1LE_0LA0RE_1RD1RE_1LG1RF_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6051_04 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD1LG_---1LE_0RA1LA_1RA0LG_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD1RG_---1RE_0LA1RA_1LA0RG_1RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6051_05 : ~halts (TM_from_str "1RB0RG_0LC0LB_0RE0LD_1LB---_1LC0RF_1RE1RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RB_0LE0RD_1RB---_1RC0LF_1LE1LG_0LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6051_06 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1LE_0LD0RA_1LF---_1LA0LG_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LB_1RD1RE_0RD0LA_1RF---_1RA0RG_0RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6051_07 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_0LE0LF_---0RB_0LA1LA_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1RB1LC_0RE0RF_---0LB_0RA1RA_0LC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6051_08 : ~halts (TM_from_str "1RB0RG_0RC1RB_1RD1RA_1LE1RC_0RA0LF_1LE0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LB_1LD1LA_1RE1LC_0LA0RF_1RE0RE_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6051_09 : ~halts (TM_from_str "1RB0RG_1LC0LB_1LF1LD_0RE1LB_---0RF_1RA1RG_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_1RF1RD_0LE1RB_---0LF_1LA1LG_0RE1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6051_10 : ~halts (TM_from_str "1RB0RG_1LC0RB_1LE0RD_0LF1LA_0LC0LD_1RA0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_1RE0LD_0RF1RA_0RC0RD_1LA0RA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6051_11 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD0LC_0RE0LF_1RC0RA_1RA1LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD0RC_0LE0RF_1LC0LA_1LA1RE_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6051_12 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD1RC_1LE1RD_1LF0LE_1RA0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LD1LC_1RE1LD_1RF0RE_1LA0RE_0LB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6051_13 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RA1RD_1RF0LE_0RD1LE_0LB1RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1LA1LD_1LF0RE_0LD1RE_0RB1LC_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6051_14 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1LE1LE_1RF0LC_1LG1LF_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_1RE1RE_1LF0RC_1RG1RF_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6051_15 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RE0LD_0LE0LC_1RF0RG_1RB---_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0LE0RD_0RE0RC_1LF0LG_1LB---_0LF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6051_16 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LD_0RE1LC_1RC0RF_0RB1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RD_0LE1RC_1LC0LF_0LB1LF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6051_17 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RE0LD_1LC1LF_0LD0RC_0RA0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LE0RD_1RC1RF_0RD0LC_0LA0RC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6051_18 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RF1LD_1LE0LC_1LB---_0LB0RA_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LB_0LF1RD_1RE0RC_1RB---_0RB0LA_0LA1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6051_19 : ~halts (TM_from_str "1RB0RG_1RC---_0RD1RA_0LE0LD_1LF1LA_0RG1LD_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0LD1LA_0RE0RD_1RF1RA_0LG1RD_0RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6051_20 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD1RG_---0LE_1LA1LE_0RG1LF_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD1LG_---0RE_1RA1RE_0LG1RF_0LD1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6051_21 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD---_1RB0LE_0LE1RD_1LF0RA_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD---_1LB0RE_0RE1LD_1RF0LA_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6051_22 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD0LG_1RE1LE_0RA0LC_1RA---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_0RD0RG_1LE1RE_0LA0RC_1LA---_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6051_23 : ~halts (TM_from_str "1RB1LA_0LC0RC_1LG1RD_1LE1RC_---1LF_0LG0LE_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LC_1RG1LD_1RE1LC_---1RF_0RG0RE_0LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6051_24 : ~halts (TM_from_str "1RB1LA_0RC1LE_0RD1RF_1LE1RE_1RD0LA_0RG1RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_0LD1LF_1RE1LE_1LD0RA_0LG1LD_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
