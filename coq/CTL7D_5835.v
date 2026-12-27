(* CTL7D_5835.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5835) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5835_00 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB0LD_0LE0LB_0RF1LD_0RB---_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LB0RD_0RE0RB_0LF1RD_0LB---_1LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5835_01 : ~halts (TM_from_str "1RB0RG_1LC1LF_0LD0LC_0RE1LE_0RA1LC_---1LB_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_0RD0RC_0LE1RE_0LA1RC_---1RB_1LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5835_02 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LE0LD_0LC---_1RB0LF_1LB1RA_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_1RE0RD_0RC---_1LB0RF_1RB1LA_1RC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5835_03 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1RE1LF_1RB0RB_1LG0LC_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_1LE1RF_1LB0LB_1RG0RC_1RE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5835_04 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF0LD_0LE1LF_0RB---_1LG0LC_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RF0RD_0RE1RF_0LB---_1RG0RC_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5835_05 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LA1RD_1RG1LE_0LF0LE_0LD0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_0RA1LD_1LG1RE_0RF0RE_0RD0LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5835_06 : ~halts (TM_from_str "1RB0RG_1LC1RD_0RG0LD_1RA0LE_1RC0LF_0RF1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_0LG0RD_1LA0RE_1LC0RF_0LF1LB_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5835_07 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RA0LD_1RA0LE_0RB0LF_0RF1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1LA0RD_1LA0RE_0LB0RF_0LF1LB_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5835_08 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RF0LD_1LE0LC_0LB1LC_1RA0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0LF0RD_1RE0RC_0RB1RC_1LA0LC_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5835_09 : ~halts (TM_from_str "1RB0RG_1RC0RF_0RD0RF_1LE---_0LE1RB_1LF0RA_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_0LD0LF_1RE---_0RE1LB_1RF0LA_1RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5835_10 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0LC_0RA1LE_1LC0RF_---0LB_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD0RC_0LA1RE_1RC0LF_---0RB_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5835_11 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0LF_1RE1LE_1RB1RG_0RC1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0RF_1LE1RE_1LB1LG_0LC1RF_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5835_12 : ~halts (TM_from_str "1RB1LA_0LC0RA_0LG0LD_0RE0LC_0RF---_1LB1RF_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LA_0RG0RD_0LE0RC_0LF---_1RB1LF_1RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5835_13 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LD0LB_1RE0RB_0RA1RD_1LG0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RF_1RD0RB_1LE0LB_0LA1LD_1RG0LD_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5835_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF0LD_0LE0LC_1LF1LD_1RG---_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF0RD_0RE0RC_1RF1RD_1LG---_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5835_15 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RD0LC_1LB0RE_1RG1RA_1RB1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_0LD0RC_1RB0LE_1LG1LA_1LB1LE_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5835_16 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LA0RB_1RF1LE_0RC0LG_1RB---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_1RA0LB_1LF1RE_0LC0RG_1LB---_1RD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5835_17 : ~halts (TM_from_str "1RB1LB_0LC0LB_0RF1RD_1RE0RG_1LA0RA_0RD---_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RB_0LF1LD_1LE0LG_1RA0LA_0LD---_1LF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5835_18 : ~halts (TM_from_str "1RB1LB_0LC1RG_0RD0LD_1LE0RB_1RF1LC_0LE0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LG_0LD0RD_1RE0LB_1LF1RC_0RE0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5835_19 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD0LF_1LE0LA_---1LA_1RG0RG_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1LD0RF_1RE0RA_---1RA_1LG0LG_1RF1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5835_20 : ~halts (TM_from_str "1RB1LB_0RC0LF_1LD0LE_1LC0RB_1RF0LE_1RG---_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_1RD0RE_1RC0LB_1LF0RE_1LG---_0LD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5835_21 : ~halts (TM_from_str "1RB1LB_0RC1LC_0RD0LB_0RE1RG_1LF0LA_0LE---_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RC_0LD0RB_0LE1LG_1RF0RA_0RE---_1RB1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5835_22 : ~halts (TM_from_str "1RB1LB_0RC1LF_1LD0RE_0LE---_1LA1RE_0LG0LA_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RF_1RD0LE_0RE---_1RA1LE_0RG0RA_1LD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5835_23 : ~halts (TM_from_str "1RB1LB_0RC1RG_0LD0RA_1LE0LA_---0LF_1LG1LD_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LG_0RD0LA_1RE0RA_---0RF_1RG1RD_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5835_24 : ~halts (TM_from_str "1RB1LB_1LA0RC_1LF1RD_0RG1LE_0LF0LC_1RD1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0LC_1RF1LD_0LG1RE_0RF0RC_1LD1RD_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
