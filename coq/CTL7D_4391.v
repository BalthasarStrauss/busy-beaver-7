(* CTL7D_4391.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4391) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4391_00 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD1RF_0RE---_1LA0LC_1RE0RA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1LD1LF_0LE---_1RA0RC_1LE0LA_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4391_01 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RC_1LE1RD_1RF0LF_1RB1LA_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD0LC_1RE1LD_1LF0RF_1LB1RA_0RF0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4391_02 : ~halts (TM_from_str "1RB0LG_1RC0LD_0RD0RF_1LA1RE_1LE1LB_0LF0RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_0LD0LF_1RA1LE_1RE1RB_0RF0LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4391_03 : ~halts (TM_from_str "1RB0LG_1RC0RC_1RD0RE_1LE1LB_1LA0LF_1LE0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1LD0LE_1RE1RB_1RA0RF_1RE0RE_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4391_04 : ~halts (TM_from_str "1RB0RA_0LC0LG_1RF1LD_1LE0RD_1LF---_1LG1RA_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_1LF1RD_1RE0LD_1RF---_1RG1LA_1LF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4391_05 : ~halts (TM_from_str "1RB0RA_0LC1RF_0LD1LB_0LE0LA_1LF0LF_1LA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LF_0RD1RB_0RE0RA_1RF0RF_1RA1LG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4391_06 : ~halts (TM_from_str "1RB0RA_1LC1RB_1RF0LD_0LE0LC_1LF---_1RC0LG_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LB_1LF0RD_0RE0RC_1RF---_1LC0RG_0LD1RA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4391_07 : ~halts (TM_from_str "1RB0RA_1RC0LG_0LD0RE_0RF1LC_---0LC_1RA1LG_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_0RD0LE_0LF1RC_---0RC_1LA1RG_1RD1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4391_08 : ~halts (TM_from_str "1RB0RB_1LC0LG_1RE0LD_1LB1LD_1RA0RF_0RE0RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_1LE0RD_1RB1RD_1LA0LF_0LE0LC_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4391_09 : ~halts (TM_from_str "1RB0RB_1LC1RD_0RF1LD_1LE0LE_0LF0LA_1RA0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0LF1RD_1RE0RE_0RF0RA_1LA0RG_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4391_10 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RD0LB_0RG0RA_1RF1LE_1LB0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1LD0RB_0LG0LA_1LF1RE_1RB0LB_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4391_11 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LD_0RF0RA_1RG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RD_0LF0LA_1LG1LA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4391_12 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_1LC1RE_0LF1RG_1LD1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_1RC1LE_0RF1LG_1RD1RF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4391_13 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RD0LB_1RA0LA_1RF1LB_1RG1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_1LD0RB_1LA0RA_1LF1RB_1LG1LF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4391_14 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RE0LD_1LB0LG_0RA1RE_0RA1LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_1LE0RD_1RB0RG_0LA1LE_0LA1RB_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4391_15 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RE0LD_1LB1LD_0RD0RA_1RG---_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_1LE0RD_1RB1RD_0LD0LA_1LG---_0RC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4391_16 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RF0LD_1LE1LD_1LC0LC_0RE0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LF0RD_1RE1RD_1RC0RC_0LE0LA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4391_17 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LD0LD_1LA0LC_0RF0RG_1LB1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LE_1RD0RD_1RA0RC_0LF0LG_1RB1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4391_18 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1LC_1LE1LF_1RF0LC_1RA0RG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RD1RC_1RE1RF_1LF0RC_1LA0LG_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4391_19 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1LC_1LE1LF_1RF0LC_1RA0RG_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RD1RC_1RE1RF_1LF0RC_1LA0LG_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4391_20 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1LC_1LE1LF_1RF0LC_1RA0RG_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RD1RC_1RE1RF_1LF0RC_1LA0LG_1LE0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4391_21 : ~halts (TM_from_str "1RB0RD_0RC0RE_1LD0LD_1RB0LG_1LF0RA_1LC---_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LE_1RD0RD_1LB0RG_1RF0LA_1RC---_1RF1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4391_22 : ~halts (TM_from_str "1RB0RD_0RC0RG_0LD---_1RE0LF_1LD0RA_1LG1LF_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LG_0RD---_1LE0RF_1RD0LA_1RG1RF_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4391_23 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD1LC_0LE0LB_0RA1RF_1RE0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1RD1RC_0RE0RB_0LA1LF_1LE0LG_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4391_24 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LD1RE_1RA0LC_0LF0RG_1LC1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_1RD1LE_1LA0RC_0RF0LG_1RC1RF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
