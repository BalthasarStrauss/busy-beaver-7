(* CTL7D_4975.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4975) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4975_00 : ~halts (TM_from_str "1RB0RF_1LC0LG_0LE1LD_1LC0LC_1RF1LE_0RG1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_0RE1RD_1RC0RC_1LF1RE_0LG1LB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4975_01 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LD0LB_1LE0RE_1RA0LB_0RB0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1RD0RB_1RE0LE_1LA0RB_0LB0LD_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4975_02 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LD1LC_1LE1RD_0RA1LB_---1RA_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1RD1RC_1RE1LD_0LA1RB_---1LA_1LD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4975_03 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD0LC_1RD1LE_0LG1LA_1LA1RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD0RC_1LD1RE_0RG1RA_1RA1LD_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4975_04 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LB_1RE0LC_1RA0RD_1LD1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RB_1LE0RC_1LA0LD_1RD1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4975_05 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1LB_0LE0LC_0RA1LB_1RG1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1RB_0RE0RC_0LA1RB_1LG1LB_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4975_06 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RF1LD_1LE1RG_1LF0LB_1LB1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LF1RD_1RE1LG_1RF0RB_1RB1LA_---0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4975_07 : ~halts (TM_from_str "1RB0RF_1LC0RE_---0LD_1LE1LD_1RA0RG_0LE1RC_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_---0RD_1RE1RD_1LA0LG_0RE1LC_1RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4975_08 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LC_1RB0LG_1LD1RF_1LE1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RC_1LB0RG_1RD1LF_1RE1LA_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4975_09 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LF0LD_1LE1LD_1RA0RC_0LE1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RF0RD_1RE1RD_1LA0LC_0RE1LG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4975_10 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LG0LD_1LE1LD_1RA0RC_0LE1RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RG0RD_1RE1RD_1LA0LC_0RE1LC_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4975_11 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RA0LD_0LE1LD_1RC0LD_---0RG_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1LA0RD_0RE1RD_1LC0RD_---0LG_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4975_12 : ~halts (TM_from_str "1RB0RF_1LC0RF_---1LD_0LE0LB_0RF0LA_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---1RD_0RE0RB_0LF0RA_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4975_13 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_1LE0LE_0RF0LC_1LB1RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1LA0RD_1RE0RE_0LF0RC_1RB1LC_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4975_14 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RE0LD_0LB1RD_---1LF_0RG1RA_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1LE0RD_0RB1LD_---1RF_0LG1LA_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4975_15 : ~halts (TM_from_str "1RB0RF_1LC1LC_0LD0LC_1RE0LB_0RA1RG_1LD---_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_0RD0RC_1LE0RB_0LA1LG_1RD---_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4975_16 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LD0LC_1LA1LD_1RA1RF_1LG1RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1RD0RC_1RA1RD_1LA1LF_1RG1LE_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4975_17 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LD0LC_1LA1LD_1RG1RF_1LA1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1RD0RC_1RA1RD_1LG1LF_1RA1LE_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4975_18 : ~halts (TM_from_str "1RB0RF_1LC1RA_---1LD_0LE1LG_1LA0LC_1RE1RB_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_---1RD_0RE1RG_1RA0RC_1LE1LB_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4975_19 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RE1LD_1RC0LE_0LD1LF_1RB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0LE1RD_1LC0RE_0RD1RF_1LB1RG_---0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4975_20 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE1LD_0LF0LE_1RA0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE1RD_0RF0RE_1LA0RG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4975_21 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LF0LD_1RE1LC_1LD1RE_1RG0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RF0RD_1LE1RC_1RD1LE_1LG0LE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4975_22 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RB1LD_0LE0LC_0RF1RB_1RG1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LB1RD_0RE0RC_0LF1LB_1LG1LB_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4975_23 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD1LD_1LE0LE_1LA1LD_0RG1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD1RD_1RE0RE_1RA1RD_0LG1LB_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4975_24 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LD0LB_1RE0LD_0RA0RG_0RC1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_0RD0RB_1LE0RD_0LA0LG_0LC1RD_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
