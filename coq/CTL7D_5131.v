(* CTL7D_5131.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5131) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5131_00 : ~halts (TM_from_str "1RB0LE_0LC0LB_1RF1RD_1LA1RG_1LB0LC_1LF0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RB_1LF1LD_1RA1LG_1RB0RC_1RF0LC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5131_01 : ~halts (TM_from_str "1RB0LE_0LC0LE_1RD1RC_1LA1RF_1RB0LB_0RF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RE_1LD1LC_1RA1LF_1LB0RB_0LF1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5131_02 : ~halts (TM_from_str "1RB0LE_0LC0RE_1LC0LD_1LA0RC_1RF0LG_0RB0RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LE_1RC0RD_1RA0LC_1LF0RG_0LB0LD_0LF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5131_03 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1RA_1RE0RG_1LA0LF_0LE0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1LA_1LE0LG_1RA0RF_0RE0LA_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5131_04 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1LC_1RC0RB_0LG1LF_1LA1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA1RC_1LC0LB_0RG1RF_1RA1RD_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5131_05 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RB_1LE1RG_1RB1LD_0RA1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LB_1RE1LG_1LB1RD_0LA1LF_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5131_06 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RB_1RD1LE_0LA1LF_0RC1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1RD1LB_1LD1RE_0RA1RF_0LC1RD_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5131_07 : ~halts (TM_from_str "1RB0LE_1LB1RC_0RG0RD_1LE1RB_1LF---_1LG0LG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_0LG0LD_1RE1LB_1RF---_1RG0RG_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5131_08 : ~halts (TM_from_str "1RB0LE_1LC---_1RE1RD_1LA1RD_1LF0RC_0LA0LG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1LE1LD_1RA1LD_1RF0LC_0RA0RG_1LD0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5131_09 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LD0LF_0LC1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RD0RF_0RC1LG_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5131_10 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LD1LC_1LE0LF_1RF1RA_1LG1LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1RD1RC_1RE0RF_1LF1LA_1RG1RB_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5131_11 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA0RD_1RB1LE_1LB---_0RB1RG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RA0LD_1LB1RE_1RB---_0LB1LG_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5131_12 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RD0RC_1LE0RE_0LF0LB_1LA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1LD0LC_1RE0LE_0RF0RB_1RA1RG_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5131_13 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LD0LC_0RA0LB_1RD0RG_0RE---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RD0RC_0LA0RB_1LD0LG_0LE---_0RA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5131_14 : ~halts (TM_from_str "1RB0LE_1RC0LF_0RD0RA_1LE0RG_1LA1LD_0RF1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_0LD0LA_1RE0LG_1RA1RD_0LF1RB_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5131_15 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD0RG_1LF1LE_0LC1LC_1LA---_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RG_1RD0LG_1RF1RE_0RC1RC_1RA---_1RF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5131_16 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD1RA_1LA1RD_0LD0LF_0LB0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0RD1LA_1RA1LD_0RD0RF_0RB0RD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5131_17 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD1RA_1LA1RD_0LD0LF_0LB1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0RD1LA_1RA1LD_0RD0RF_0RB1RA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5131_18 : ~halts (TM_from_str "1RB0LE_1RC1LD_1LD1RF_---1LE_1LF1LB_1RG1RA_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1RD1LF_---1RE_1RF1RB_1LG1LA_1RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5131_19 : ~halts (TM_from_str "1RB0LF_0LB1LC_0LD---_1RE0RE_1LF0RD_1RG1LD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1RC_0RD---_1LE0LE_1RF0LD_1LG1RD_0RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5131_20 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LD0RB_1LE1LA_1RC---_1LG0LD_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1RD0LB_1RE1RA_1LC---_1RG0RD_0LD0RA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5131_21 : ~halts (TM_from_str "1RB0LF_0LC1LC_1RD0LC_1RE0RC_1LA0RG_1RA1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RC_1LD0RC_1LE0LC_1RA0LG_1LA1RA_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5131_22 : ~halts (TM_from_str "1RB0LF_0LC1LC_1RD0LC_1RE0RC_1LA0RG_1RA1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RC_1LD0RC_1LE0LC_1RA0LG_1LA1RA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5131_23 : ~halts (TM_from_str "1RB0LF_0LC1LD_1RE0RD_1RC0LD_1LA0RG_1RA1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RD_1LE0LD_1LC0RD_1RA0LG_1LA1RA_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5131_24 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD0RF_1LE1LG_0LA0LB_0RC0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD0LF_1RE1RG_0RA0RB_0LC0LE_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
