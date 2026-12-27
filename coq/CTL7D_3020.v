(* CTL7D_3020.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3020) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3020_00 : ~halts (TM_from_str "1RB1LG_0RC1LF_1RD0LD_0RE1LG_1LA1RD_1RA1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_1LD0RD_0LE1RG_1RA1LD_1LA1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3020_01 : ~halts (TM_from_str "1RB1LG_0RC1RE_0RD1RA_0LE0LA_1LF---_0LA0LF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_0LD1LA_0RE0RA_1RF---_0RA0RF_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3020_02 : ~halts (TM_from_str "1RB1LG_0RC1RF_0LD0RG_0RE---_1LF0LC_0LA1RB_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_0RD0LG_0LE---_1RF0RC_0RA1LB_1LF0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3020_03 : ~halts (TM_from_str "1RB1LG_0RC1RG_1RD---_0RE0RF_1LF0LB_0RB0LE_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LG_1LD---_0LE0LF_1RF0RB_0LB0RE_1RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3020_04 : ~halts (TM_from_str "1RB1LG_0RC1RG_1RD0LF_0RE0LB_1LF---_1LC0LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LG_1LD0RF_0LE0RB_1RF---_1RC0RC_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3020_05 : ~halts (TM_from_str "1RB1LG_1LC---_0RE0LD_1LE0LC_1RF1RG_0RA0RD_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_0LE0RD_1RE0RC_1LF1LG_0LA0LD_0LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3020_06 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE1LD_1LA---_1RB0RF_1RA0LD_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE1RD_1RA---_1LB0LF_1LA0RD_0LF0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3020_07 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_1LE0LD_1RB1LB_1LA1RF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_---0RD_1RE0RD_1LB1RB_1RA1LF_0RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3020_08 : ~halts (TM_from_str "1RB1LG_1LC0RF_---1LD_1LE0LA_1LA1RE_0LE1RB_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_---1RD_1RE0RA_1RA1LE_0RE1LB_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3020_09 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RB1LD_0LE1LB_1LA---_1RA0LE_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0LB1RD_0RE1RB_1RA---_1LA0RE_1RC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3020_10 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RC1LD_1LE1RB_0LC0LA_0LF0RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1LC1RD_1RE1LB_0RC0RA_0RF0LD_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3020_11 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_0RE---_1LC0RF_1LF1RA_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_0LE---_1RC0LF_1RF1LA_0LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3020_12 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0LG_1RE0RC_0RF1RB_0LG1RE_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD0RG_1LE0LC_0LF1LB_0RG1LE_1RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3020_13 : ~halts (TM_from_str "1RB1LG_1RC0LA_0RD1RA_1RE1RB_1LF0LB_---1LE_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_0LD1LA_1LE1LB_1RF0RB_---1RE_1LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3020_14 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD0RE_1LE---_1LB1RF_0LG0RA_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0LD0LE_1RE---_1RB1LF_0RG0LA_1LE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3020_15 : ~halts (TM_from_str "1RB1LG_1RC0RC_1LD0LF_1LE1RB_1LA0LD_0RA0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_1RD0RF_1RE1LB_1RA0RD_0LA0RA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3020_16 : ~halts (TM_from_str "1RB1LG_1RC0RD_0LB0RC_1LE1RB_1LF1LD_1LA0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_0RB0LC_1RE1LB_1RF1RD_1RA0RE_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3020_17 : ~halts (TM_from_str "1RB1LG_1RC0RF_1RD0LC_0RE0LF_0LF---_1LG1RA_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1LD0RC_0LE0RF_0RF---_1RG1LA_0RB1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3020_18 : ~halts (TM_from_str "1RB1LG_1RC0RF_1RD0LE_1LE1RC_1LA1LD_1RE1RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1LD0RE_1RE1LC_1RA1RD_1LE1LB_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3020_19 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD1RE_1RF0LC_0RC1RD_---1LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD1LE_1LF0RC_0LC1LD_---1RG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3020_20 : ~halts (TM_from_str "1RB1LG_1RC1LE_1RD0RF_1LB1RG_1LB0LB_---1RC_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RE_1LD0LF_1RB1LG_1RB0RB_---1LC_0LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3020_21 : ~halts (TM_from_str "1RB1RA_0LC---_0LG0RD_1RE1RC_1LF1LC_1RA1LG_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC---_0RG0LD_1LE1LC_1RF1RC_1LA1RG_1RE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3020_22 : ~halts (TM_from_str "1RB1RA_0LC0LF_1RF1RD_1RE0RG_0RC0LE_1LE1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RF_1LF1LD_1LE0LG_0LC0RE_1RE1RF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3020_23 : ~halts (TM_from_str "1RB1RA_0LC1RC_0RA1LD_1LE0LF_0RA---_1LC1LG_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LC_0LA1RD_1RE0RF_0LA---_1RC1RG_0RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3020_24 : ~halts (TM_from_str "1RB1RA_0RC1LF_1RD0RE_1LE---_0LA1LE_0RD0LG_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RF_1LD0LE_1RE---_0RA1RE_0LD0RG_1RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
