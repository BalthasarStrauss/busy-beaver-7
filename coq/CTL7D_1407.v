(* CTL7D_1407.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1407) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1407_00 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD1LC_0RE0LG_1RB0RF_1RA0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD1RC_0LE0RG_1LB0LF_1LA0RD_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1407_01 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD0LA_---0LB_0RF1RA_0RD1RG_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD0RA_---0RB_0LF1LA_0LD1LG_1RG1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1407_02 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0LE_1LE1RB_1RF0LD_0LD0RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1RD0RE_1RE1LB_1LF0RD_0RD0LE_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1407_03 : ~halts (TM_from_str "1RB1LC_1LC0RA_0LF1LD_1LE0LG_1RB0LD_---1RE_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LA_0RF1RD_1RE0RG_1LB0RD_---1LE_0RA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1407_04 : ~halts (TM_from_str "1RB1LC_1LC0RC_1RF1LD_0LE---_1LB0RF_0LG0RA_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LC_1LF1RD_0RE---_1RB0LF_0RG0LA_1RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1407_05 : ~halts (TM_from_str "1RB1LC_1LC0RG_0RF0LD_1LE0LA_0LB0RB_0RA1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LG_0LF0RD_1RE0RA_0RB0LB_0LA1LC_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1407_06 : ~halts (TM_from_str "1RB1LC_1LC1RB_1LF1LD_1LA0RE_1LE1RD_---1RG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_1RF1RD_1RA0LE_1RE1LD_---1LG_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1407_07 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LD1LA_1RG0LC_1RF0RG_0RC---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_0RD1RA_1LG0RC_1LF0LG_0LC---_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1407_08 : ~halts (TM_from_str "1RB1LC_1RC1RE_0RD0LC_1LE---_1LF0RG_1LG0RC_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_0LD0RC_1RE---_1RF0LG_1RG0LC_1LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1407_09 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD0RD_1RF0LE_1RC1LE_---0RG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD0LD_1LF0RE_1LC1RE_---0LG_1LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1407_10 : ~halts (TM_from_str "1RB1LD_0LC0RD_---1LA_1RE1LF_1RF1RD_0LG0LC_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LD_---1RA_1LE1RF_1LF1LD_0RG0RC_1LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1407_11 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LG1RD_1LE0LA_1LA1RE_---0RG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_1RG1LD_1RE0RA_1RA1LE_---0LG_1RB0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1407_12 : ~halts (TM_from_str "1RB1LD_0LC1LB_0RD1LA_1RE1RG_0LB0RF_---1RC_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RB_0LD1RA_1LE1LG_0RB0LF_---1LC_0LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1407_13 : ~halts (TM_from_str "1RB1LD_0LC1LC_1RA1LC_0LC1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RC_1LA1RC_0RC1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1407_14 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA1RF_1RE1RE_0LA1LE_---0RG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RA1LF_1LE1LE_0RA1RE_---0LG_1LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1407_15 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LD0RF_1LE0LG_0LA0LD_0RB0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RD0LF_1RE0RG_0RA0RD_0LB0LE_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1407_16 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_1LB0LF_1LF0RE_0RG1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RC_1RD1LE_1RB0RF_1RF0LE_0LG1RA_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1407_17 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD0RE_1LE0LF_0LA1LE_1LG0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1RD0LE_1RE0RF_0RA1RE_1RG0LA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1407_18 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD0RA_0LE---_1LG1LF_1LB0LC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD0LA_0RE---_1RG1RF_1RB0RC_1RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1407_19 : ~halts (TM_from_str "1RB1LD_0RC1RE_0LD1RG_1LA0LD_1RA1RF_1RD0RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_0RD1LG_1RA0RD_1LA1LF_1LD0LF_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1407_20 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD0RE_0LA0LD_1RB1RG_1LD1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RD0LE_0RA0RD_1LB1LG_1RD1LB_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1407_21 : ~halts (TM_from_str "1RB1LD_1LC0LA_---0LD_1LE0LB_1RF1LE_1RG0RE_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RA_---0RD_1RE0RB_1LF1RE_1LG0LE_0RD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1407_22 : ~halts (TM_from_str "1RB1LD_1LC0LD_0RA1LB_1LE0RF_1LF1LG_1RD0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RD_0LA1RB_1RE0LF_1RF1RG_1LD0RC_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1407_23 : ~halts (TM_from_str "1RB1LD_1LC0RA_---1RA_0LC1LE_1LF0LG_1RB0LE_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_---1LA_0RC1RE_1RF0RG_1LB0RE_0RA1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1407_24 : ~halts (TM_from_str "1RB1LD_1LC1LB_1LD0LB_0RE1RE_0RG1RF_0RA1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_1RD0RB_0LE1LE_0LG1LF_0LA1LD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
