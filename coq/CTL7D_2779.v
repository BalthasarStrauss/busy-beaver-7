(* CTL7D_2779.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2779) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2779_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_1RE1LF_1LA1LE_0RG0RA_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD---_1LE1RF_1RA1RE_0LG0LA_1LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2779_01 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RF1RB_---1LE_1RF0LA_0RG0RC_1LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1LF1LB_---1RE_1LF0RA_0LG0LC_1RG1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2779_02 : ~halts (TM_from_str "1RB0LE_1LC0RA_0LD1LD_1RE0LG_1LA0RF_1RC0RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0RD1RD_1LE0RG_1RA0LF_1LC0LC_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2779_03 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RD1RC_1LE1LA_1LF---_0LG0LF_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0LD1LC_1RE1RA_1RF---_0RG0RF_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2779_04 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RG1LD_1RE---_1LA0RF_0LG1RE_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0LG1RD_1LE---_1RA0LF_0RG1LE_1RB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2779_05 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RB1LD_1LE1LF_1RC1LE_0LG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LB1RD_1RE1RF_1LC1RE_0RG0RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2779_06 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LD1LA_1RB1RE_1RF0LC_1LD0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RD1RA_1LB1LE_1LF0RC_1RD0LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2779_07 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LA1LD_1RB1LC_1LG0RF_0RB1RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_0RA1RD_1LB1RC_1RG0LF_0LB1LD_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2779_08 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF0LD_1RA0LC_1RF0RG_1RA1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1LF0RD_1LA0RC_1LF0LG_1LA1LB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2779_09 : ~halts (TM_from_str "1RB0LE_1LC0RG_---1LD_1LE0LA_1LF0LB_1LA0LE_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_---1RD_1RE0RA_1RF0RB_1RA0RE_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2779_10 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LD0RC_0RE---_1LF0LG_1LA1LF_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0RD0LC_0LE---_1RF0RG_1RA1RF_0LB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2779_11 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RB1LD_1RA0LC_0RF0LE_1RA---_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1LB1RD_1LA0RC_0LF0RE_1LA---_1LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2779_12 : ~halts (TM_from_str "1RB0LE_1LC1LA_---0LD_0LE1RE_1RF0LB_1RG1LF_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RA_---0RD_0RE1LE_1LF0RB_1LG1RF_1RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2779_13 : ~halts (TM_from_str "1RB0LE_1LC1LG_1RD1LB_0RE1RA_1RF1RD_1RB---_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_1LD1RB_0LE1LA_1LF1LD_1LB---_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2779_14 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LG1LD_1RE0RG_1RF0RA_0LB---_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1RG1RD_1LE0LG_1LF0LA_0RB---_1LD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2779_15 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LD0LD_1RE0RA_0RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_1RD0RD_1LE0LA_0LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2779_16 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD1LD_1RA0LC_---1LF_0LD0LA_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1LD1RD_1LA0RC_---1RF_0RD0RA_1LA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2779_17 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RE_1RF1LA_1RD0LD_1LG0LC_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0RD0LE_1LF1RA_1LD0RD_1RG0RC_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2779_18 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RE_1RF1LA_1RD0RG_1LE0LC_1RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0RD0LE_1LF1RA_1LD0LG_1RE0RC_1LG1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2779_19 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RG_1RC1LE_1LF0LD_0LA1LF_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0LG_1LC1RE_1RF0RD_0RA1RF_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2779_20 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RA_1LE0LD_1RA0LF_0LG0LE_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LA_1RE0RD_1LA0RF_0RG0RE_1LG0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2779_21 : ~halts (TM_from_str "1RB0LE_1RC0LD_1RD1RG_0LE1LE_1RF1LD_0RA1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1LD1LG_0RE1RE_1LF1RD_0LA1RG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2779_22 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RB_0LB1RE_---1RD_1RA1LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_1RD0LB_0RB1LE_---1LD_1LA1RG_1RF1RB") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2779_23 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD1RC_1LE1RB_0LF1LG_1LA0RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD1LC_1RE1LB_0RF1RG_1RA0LD_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2779_24 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RE_---0LE_1RA1LF_0RG1LC_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LE_---0RE_1LA1RF_0LG1RC_1RA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
