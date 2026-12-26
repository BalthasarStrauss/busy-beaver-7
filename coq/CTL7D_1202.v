(* CTL7D_1202.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1202) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1202_00 : ~halts (TM_from_str "1RB0LC_0LA0RF_1RD1LA_1LE0RG_---1LA_1RC0LA_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LF_1LD1RA_1RE0LG_---1RA_1LC0RA_1LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1202_01 : ~halts (TM_from_str "1RB0LC_0LB1RC_1RD0LA_0RE1RF_1LE1RA_0RC0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB1LC_1LD0RA_0LE1LF_1RE1LA_0LC0LG_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1202_02 : ~halts (TM_from_str "1RB0LC_0LB1RC_1RD0LE_1LC0LF_0LD0LC_0RF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB1LC_1LD0RE_1RC0RF_0RD0RC_0LF1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1202_03 : ~halts (TM_from_str "1RB0LC_0LC0LB_1RE1LD_1LA0RC_0RF0LA_0RG---_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RB_1LE1RD_1RA0LC_0LF0RA_0LG---_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1202_04 : ~halts (TM_from_str "1RB0LC_0LC1RE_0LD1LC_0RA1LG_0RF1RE_0LD0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_0RD1RC_0LA1RG_0LF1LE_0RD0RA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1202_05 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LA0LD_1RC0LF_0RD0RG_1RG1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_1RA0RD_1LC0RF_0LD0LG_1LG1RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1202_06 : ~halts (TM_from_str "1RB0LC_0RC---_1LD1RC_1RA0LE_0LF0LD_0RG1RB_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1RD1LC_1LA0RE_0RF0RD_0LG1LB_1LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1202_07 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LD_0RE1LA_1LF0LB_1LG0LD_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RD_0LE1RA_1RF0RB_1RG0RD_1LD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1202_08 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LD_0RE1LA_1LF1RD_1RG1LA_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RD_0LE1RA_1RF1LD_1LG1RA_1LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1202_09 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1LA0RF_0RE1RA_0LD0LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RF_1RA0LF_0LE1LA_0RD0RG_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1202_10 : ~halts (TM_from_str "1RB0LC_0RC1RD_0RD0LE_1LE1RA_1RF0LF_1RG1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_0LD0RE_1RE1LA_1LF0RF_1LG1RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1202_11 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RE_1LE1LB_1RF0LF_0RC0RG_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1RD0LE_1RE1RB_1LF0RF_0LC0LG_1RC1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1202_12 : ~halts (TM_from_str "1RB0LC_1LA0LG_0RD1RC_1RE1RF_---1RF_1LG1LA_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RG_0LD1LC_1LE1LF_---1LF_1RG1RA_1LC1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1202_13 : ~halts (TM_from_str "1RB0LC_1LA0RA_1RD0LF_0RE0RG_---1LF_1LC1RB_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LA_1LD0RF_0LE0LG_---1RF_1RC1LB_1LD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1202_14 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD0RD_0LE0RA_1LA1LF_1LE0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_1LD0LD_0RE0LA_1RA1RF_1RE0RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1202_15 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LA_1RE1RE_1RG0LB_1RD---_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0RA_1LE1LE_1LG0RB_1LD---_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1202_16 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD0LA_1LB1RG_1RC1RF_1LD0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_0LD0RA_1RB1LG_1LC1LF_1RD0LE_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1202_17 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA0LA_0RE0LB_1RF1RB_0LF0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA0RA_0LE0RB_1LF1LB_0RF0LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1202_18 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LA_0LB0RG_0RF---_1LB0RC_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RA_0RB0LG_0LF---_1RB0LC_0RB1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1202_19 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LA_1LB0RA_1RF0LD_1RC1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RA_1RB0LA_1LF0RD_1LC1LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1202_20 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LD_0LB0LC_1RF---_1RG0RC_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RD_0RB0RC_1LF---_1LG0LC_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1202_21 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LA_1RB0LF_1RF1RD_1LD1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RA_1LB0RF_1LF1LD_1RD1LG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1202_22 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_1RB---_1LB0RF_1RG1RB_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_1LB---_1RB0LF_1LG1LB_1LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1202_23 : ~halts (TM_from_str "1RB0LC_1LC0LB_0RD1LA_1RF1RE_0RC---_0RA1RG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RB_0LD1RA_1LF1LE_0LC---_0LA1LG_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1202_24 : ~halts (TM_from_str "1RB0LC_1LC0LG_0LD0LC_0RE1LF_1RE0RA_1LD0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RG_0RD0RC_0LE1RF_1LE0LA_1RD0RB_---1RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
