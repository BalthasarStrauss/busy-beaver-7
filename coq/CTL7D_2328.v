(* CTL7D_2328.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2328) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2328_00 : ~halts (TM_from_str "1RB0RE_1LC1LE_0RF0LD_0LE1RB_1RF0LB_1RA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_0LF0RD_0RE1LB_1LF0RB_1LA1LG_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2328_01 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RD1LB_0RE1RA_1RF1RD_1RB---_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1LD1RB_0LE1LA_1LF1LD_1LB---_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2328_02 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RD0LC_1LE0RB_1RG0LF_0LB0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1LD0RC_1RE0LB_1LG0RF_0RB0RF_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2328_03 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LF1LA_1RG1RB_0RD0LC_0LA1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0RF1RA_1LG1LB_0LD0RC_0RA1RF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2328_04 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_1LE0LC_1RA1LE_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RC_1RE0RC_1LA1RE_0LE1LG_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2328_05 : ~halts (TM_from_str "1RB0RE_1RC---_1RD1RC_1LE0LF_0RF1RA_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD1LC_1RE0RF_0LF1LA_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2328_06 : ~halts (TM_from_str "1RB0RE_1RC0LA_1LD---_0RF1LE_1RG0LD_0LE1LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RA_1RD---_0LF1RE_1LG0RD_0RE1RF_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2328_07 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1RA_0LA1LB_1RF1RC_0RD0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD1LA_0RA1RB_1LF1LC_0LD0LG_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2328_08 : ~halts (TM_from_str "1RB0RE_1RC0RF_1RD---_1LA0LE_1LD1LE_1RD0RG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1LD---_1RA0RE_1RD1RE_1LD0LG_0LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2328_09 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD---_1RF1LA_1LG0RF_1LF0RD_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD---_1LF1RA_1RG0LF_1RF0LD_0RC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2328_10 : ~halts (TM_from_str "1RB0RF_0LC---_1LE1RD_1LC1LE_1RA0LD_1RG0RE_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RE1LD_1RC1RE_1LA0RD_1LG0LE_1LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2328_11 : ~halts (TM_from_str "1RB0RF_0LC1LB_0LD1LB_1RE0RB_1RD0RA_0RG1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RB_0RD1RB_1LE0LB_1LD0LA_0LG1LD_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2328_12 : ~halts (TM_from_str "1RB0RF_0LC1RC_0RE0RD_1LE---_0LF1RA_1RA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_0LE0LD_1RE---_0RF1LA_1LA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2328_13 : ~halts (TM_from_str "1RB0RF_0RC---_0LD1LD_1LE0LC_1RA0LD_1RG0LB_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_0RD1RD_1RE0RC_1LA0RD_1LG0RB_0LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2328_14 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RE_1LB0LC_0RC1RA_1RG0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LE_1RB0RC_0LC1LA_1LG0LD_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2328_15 : ~halts (TM_from_str "1RB0RF_0RC1RB_0LD0RA_1LE---_0LF1LF_1RB0LG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LB_0RD0LA_1RE---_0RF1RF_1LB0RG_1RD1RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2328_16 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD1RD_1LE0LE_1RA1LD_---1RA_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD1LD_1RE0RE_1LA1RD_---1LA_1RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2328_17 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD0LD_1RE1LD_0LA0RB_1RA0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB0RC_1LD0RD_1LE1RD_0RA0LB_1LA0LG_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2328_18 : ~halts (TM_from_str "1RB0RF_1LC0LG_0LE1LD_1LC0LA_0RF1RG_1RA1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_0RE1RD_1RC0RA_0LF1LG_1LA1LD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2328_19 : ~halts (TM_from_str "1RB0RF_1LC0RF_---0LD_1LE1LG_1LA0RD_1RA0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---0RD_1RE1RG_1RA0LD_1LA0RG_1RF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2328_20 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD0LC_1RD1LE_---0LA_1LA0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0RD0RC_1LD1RE_---0RA_1RA0LG_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2328_21 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LA0RD_1LF0LE_1LD---_0LC0LD_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RA0LD_1RF0RE_1RD---_0RC0RD_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2328_22 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD0LB_1RE1LC_---1RA_1RE0LG_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RD0RB_1LE1RC_---1LA_1LE0RG_1RB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2328_23 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LA0LD_1RE0LE_0RB0LG_1LC1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_0RA0RD_1LE0RE_0LB0RG_1RC1LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2328_24 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LA0LD_1RE0LE_0RB1LG_1LC1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_0RA0RD_1LE0RE_0LB1RG_1RC1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
