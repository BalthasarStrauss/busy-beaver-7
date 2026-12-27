(* CTL7D_4267.v — 24 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4267) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4267_00 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD0LC_1LE1LD_1RA0LE_---1RG_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_1RD0RC_1RE1RD_1LA0RE_---1LG_0LE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4267_01 : ~halts (TM_from_str "1RB1RG_0LC0RC_0RE0RD_1LA1LD_1LF---_1LD0LG_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LC_0LE0LD_1RA1RD_1RF---_1RD0RG_0LF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4267_02 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1LE_0LE1LC_1RG0LF_1LD0LF_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD1RE_0RE1RC_1LG0RF_1RD0RF_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4267_03 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1RC_1LE1RF_1LB1LD_1LF0RA_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD1LC_1RE1LF_1RB1RD_1RF0LA_0RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4267_04 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD0RD_0LE1RA_0RA1LA_1RD---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD0LD_0RE1LA_0LA1RA_1LD---_0RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4267_05 : ~halts (TM_from_str "1RB1RG_0RC1RA_0RD0RF_1RE1RB_1LF---_1RC1LG_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_0LD0LF_1LE1LB_1RF---_1LC1RG_1RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4267_06 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD1LF_0LE0LD_1LB1LD_0RB0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD1RF_0RE0RD_1RB1RD_0LB0RF_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4267_07 : ~halts (TM_from_str "1RB1RG_0RC1RE_1RD1LF_1LB0RA_1RD1LC_1RG1LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1LD1RF_1RB0LA_1LD1RC_1LG1RC_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4267_08 : ~halts (TM_from_str "1RB1RG_1LC---_0LE1RD_0RA1LE_1LG0RF_0LF1LD_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0RE1LD_0LA1RE_1RG0LF_0RF1RD_1RD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4267_09 : ~halts (TM_from_str "1RB1RG_1LC0LA_1LD0LD_1RE0LB_1RF1RE_1RA0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_1RD0RD_1LE0RB_1LF1LE_1LA0LD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4267_10 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RB1LD_0RE0LC_1RA1LB_---1LE_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1LB1RD_0LE0RC_1LA1RB_---1RE_1LA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4267_11 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA0LC_0RE0LF_1LF1RA_0LB0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RA0RC_0LE0RF_1RF1LA_0RB0RF_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4267_12 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LD1LD_1LE0LB_0LF0LC_0RA0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RD1RD_1RE0RB_0RF0RC_0LA0RF_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4267_13 : ~halts (TM_from_str "1RB1RG_1LC1LB_0LG1LD_1RE0RG_---1LF_0RD1RA_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0RG1RD_1LE0LG_---1RF_0LD1LA_1LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4267_14 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LF1LD_1RE0RF_---0RC_1RA0LB_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1RF1RD_1LE0LF_---0LC_1LA0RB_1LB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4267_15 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RG1LD_1RE---_0RB0LF_0LC0LE_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1LG1RD_1LE---_0LB0RF_0RC0RE_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4267_16 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LE1LD_0LE1LC_0RF0LC_1RF1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1RE1RD_0RE1RC_0LF0RC_1LF1RA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4267_17 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LE0LD_0RE0RG_0RB1LA_1RD0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0RE0RD_0LE0LG_0LB1RA_1LD0LE_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4267_18 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RB1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LB1RA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4267_19 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD0RC_1LE1RD_0RA0LF_1RE0LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD0LC_1RE1LD_0LA0RF_1LE0RF_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4267_20 : ~halts (TM_from_str "1RB1RG_1RC0LC_1RD0RC_1LE1LF_---0LD_1RA1LF_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_1LD0LC_1RE1RF_---0RD_1LA1RF_1RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4267_21 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RA_0LE0LD_0RF1RB_1LE1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LA_0RE0RD_0LF1LB_1RE1RB_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4267_22 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD0LE_1LE1RA_1LC0LF_1LE1LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1LD0RE_1RE1LA_1RC0RF_1RE1RC_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4267_23 : ~halts (TM_from_str "1RB1RG_1RC1LD_1RD0RD_1LE0LF_1RF0LB_0LB0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1LD0LD_1RE0RF_1LF0RB_0RB0LA_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
