(* CTL7D_571.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 571) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_571_00 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0RD_1LF1LE_0LF1LF_1RA0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0LD_1RF1RE_0RF1RF_1LA0RD_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_571_01 : ~halts (TM_from_str "1RB0RC_1LC1LA_0LD0LB_1RE0RG_1RF---_0RA0RG_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_0RD0RB_1LE0LG_1LF---_0LA0LG_0LC0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_571_02 : ~halts (TM_from_str "1RB0RC_1LC1LA_0LG1RD_0RB1LE_---0LF_1RA0LD_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_0RG1LD_0LB1RE_---0RF_1LA0RD_1LB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_571_03 : ~halts (TM_from_str "1RB0RC_1LC1LA_1LD0RD_0LE1LD_1RF0LF_0RB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1RD0LD_0RE1RD_1LF0RF_0LB1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_571_04 : ~halts (TM_from_str "1RB0RC_1LC1LA_1LG1RD_0RB1LE_---0LF_1RA0LD_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1RG1LD_0LB1RE_---0RF_1LA0RD_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_571_05 : ~halts (TM_from_str "1RB0RC_1LC1LA_1LG1RD_0RB1LE_---0LF_1RA0LD_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1RG1LD_0LB1RE_---0RF_1LA0RD_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_571_06 : ~halts (TM_from_str "1RB0RC_1LC1LA_1LG1RD_0RB1LE_---0LF_1RD0LD_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1RG1LD_0LB1RE_---0RF_1LD0RD_0RF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_571_07 : ~halts (TM_from_str "1RB0RC_1LC1LA_1LG1RD_1RG1LE_---0LF_1RA0LD_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1RG1LD_1LG1RE_---0RF_1LA0RD_0RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_571_08 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RF1RD_0RB1LE_---0RF_0LG1LF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1LF1LD_0LB1RE_---0LF_0RG1RF_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_571_09 : ~halts (TM_from_str "1RB0RC_1LC1LB_0RD0LB_1RG0LE_1LF---_1RA0LC_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RB_0LD0RB_1LG0RE_1RF---_1LA0RC_1LA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_571_10 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RE0LD_1LB0LB_1RF0RA_0RG0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RB_1LE0RD_1RB0RB_1LF0LA_0LG0RA_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_571_11 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RE0LD_1LB0LB_1RF0RA_1RG0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RB_1LE0RD_1RB0RB_1LF0LA_1LG0RA_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_571_12 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RE0LD_1LB0LF_0RG0RA_1LC---_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RB_1LE0RD_1RB0RF_0LG0LA_1RC---_1RC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_571_13 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RE0LD_1LB0LF_1RG0RA_1LC---_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RB_1LE0RD_1RB0RF_1LG0LA_1RC---_0LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_571_14 : ~halts (TM_from_str "1RB0RC_1LC1LC_1RF0LD_1LE---_0LC0LG_0RA1LA_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RC_1LF0RD_1RE---_0RC0RG_0LA1RA_0RD1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_571_15 : ~halts (TM_from_str "1RB0RC_1LC1LC_1RF0LD_1LE1LC_1LB1RE_---1RG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RC_1LF0RD_1RE1RC_1RB1LE_---1LG_0LE0LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_571_16 : ~halts (TM_from_str "1RB0RC_1LC1LD_0LD1LC_1RE0LG_1RF0RE_1RA1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_0RD1RC_1LE0RG_1LF0LE_1LA1LE_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_571_17 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RA0LB_0RE1LE_1LF1RE_---0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_1LA0RB_0LE1RE_1RF1LE_---0RG_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_571_18 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RA0LB_1LE0LA_1LA1LF_1LG---_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_1LA0RB_1RE0RA_1RA1RF_1RG---_1LC1RD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_571_19 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RA0LD_0LE0LG_1RE1RF_0RC---_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_1LA0RD_0RE0RG_1LE1LF_0LC---_1LC0RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_571_20 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RA0LD_1LC1LE_1LF1RF_---0RG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_1LA0RD_1RC1RE_1RF1LF_---0LG_1RG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_571_21 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RF1LD_0LE1LG_1LB0RD_0LD0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_1LF1RD_0RE1RG_1RB0LD_0RD0LA_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_571_22 : ~halts (TM_from_str "1RB0RC_1LC1LE_0RD0LB_1RA0RE_1LF0LG_1LB1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_0LD0RB_1LA0LE_1RF0RG_1RB1RG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_571_23 : ~halts (TM_from_str "1RB0RC_1LC1LE_1LF0LD_1RE0LF_1RA0LB_0LA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_1RF0RD_1LE0RF_1LA0RB_0RA0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_571_24 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RA0RD_0RF0LE_1LB0LG_0RC1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_1LA0LD_0LF0RE_1RB0RG_0LC1LD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
