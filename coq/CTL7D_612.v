(* CTL7D_612.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 612) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_612_00 : ~halts (TM_from_str "1RB0LG_1LC0LD_0RD0LB_1LB1LE_1RF1RG_0LA0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_0LD0RB_1RB1RE_1LF1LG_0RA0LE_0LF---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_612_01 : ~halts (TM_from_str "1RB0LG_1LC0LD_1LE0LD_0RE---_1RF1LE_0RB1LA_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_1RE0RD_0LE---_1LF1RE_0LB1RA_1LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_612_02 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RD1RC_1LE1RG_1RB0LF_1LE0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_1LD1LC_1RE1LG_1LB0RF_1RE0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_612_03 : ~halts (TM_from_str "1RB0LG_1LC0LF_0LE0RD_0RB1LB_1RA0LA_---0RE_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_0RE0LD_0LB1RB_1LA0RA_---0LE_0RD0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_612_04 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LE1RD_1LE0RB_1LF0LB_1RC---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RE1LD_1RE0LB_1RF0RB_1LC---_1RA0RD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_612_05 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA0LB_0LB0RE_0RF1LA_1LB0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA0RB_0RB0LE_0LF1RA_1RB0LD_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_612_06 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RE0RD_1RB0LC_0RF---_1LG1RC_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1LE0LD_1LB0RC_0LF---_1RG1LC_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_612_07 : ~halts (TM_from_str "1RB0LG_1LC1LD_1LA0LB_1RG1RE_---1RF_1RC0RA_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_1RA0RB_1LG1LE_---1LF_1LC0LA_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_612_08 : ~halts (TM_from_str "1RB0LG_1LC1RB_---0RD_1RF1RE_0RD1RG_1LA1LF_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_---0LD_1LF1LE_0LD1LG_1RA1RF_1RF1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_612_09 : ~halts (TM_from_str "1RB0LG_1LC1RC_---1RD_1RF1LE_0RC1LA_1LE0RD_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LC_---1LD_1LF1RE_0LC1RA_1RE0LD_0RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_612_10 : ~halts (TM_from_str "1RB0LG_1LC1RD_---1LA_1RE1LD_1LF0RD_1LA1LF_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_---1RA_1LE1RD_1RF0LD_1RA1RF_1RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_612_11 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1LC_1LE0RC_0RG1LF_1LA0LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD1RC_1RE0LC_0LG1RF_1RA0RG_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_612_12 : ~halts (TM_from_str "1RB0LG_1RC0LG_1LD1RA_---0LE_1LF0LB_0LG0LD_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RG_1RD1LA_---0RE_1RF0RB_0RG0RD_0LA0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_612_13 : ~halts (TM_from_str "1RB0LG_1RC0LG_1LD1RA_---0LE_1LF0LB_0LG0LD_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RG_1RD1LA_---0RE_1RF0RB_0RG0RD_1LF0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_612_14 : ~halts (TM_from_str "1RB0LG_1RC0RB_0LD0RA_1LA1LE_0RE1LF_1LC---_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_0RD0LA_1RA1RE_0LE1RF_1RC---_0LC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_612_15 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RA_0LE0LC_1LF1LG_1RF1RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LA_0RE0RC_1RF1RG_1LF1LC_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_612_16 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RA_1LE1RD_1RD1LF_0LA0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LA_1RE1LD_1LD1RF_0RA0RE_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_612_17 : ~halts (TM_from_str "1RB0LG_1RC0RD_0LB1RC_1RE---_1RF1RA_1LG0LC_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_0RB1LC_1LE---_1LF1LA_1RG0RC_1RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_612_18 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RB_1RC1LE_0LA0LD_1RB1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LB_1LC1RE_0RA0RD_1LB1LA_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_612_19 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LD1RA_0LF0LE_0LD1LE_0RA---_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_1RD1LA_0RF0RE_0RD1RE_0LA---_1LF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_612_20 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_0LA1LE_---1LF_1LD0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_0RA1RE_---1RF_1RD0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_612_21 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_1RG0LE_---1LF_0LD1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_1LG0RE_---1RF_0RD1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_612_22 : ~halts (TM_from_str "1RB0LG_1RC1RB_1RD0RA_1LE---_1RC1LF_1LA1LE_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1LD0LA_1RE---_1LC1RF_1RA1RE_1RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_612_23 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LB0LF_1RE---_1RF1RE_1LG0RA_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0RB0RF_1LE---_1LF1LE_1RG0LA_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_612_24 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD0LB_1LE0RA_0LF0LE_0RG1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0LD0RB_1RE0LA_0RF0RE_0LG1RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
