(* CTL7D_6358.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6358) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6358_00 : ~halts (TM_from_str "1RB---_0LC0LE_1RA0LD_1LA0RF_0RG0LB_1LE1LC_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_1LA0RD_1RA0LF_0LG0RB_1RE1RC_1LF1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6358_01 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RF_1LE0LA_0RE1LB_1RB1RE_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LF_1RE0RA_0LE1RB_1LB1LE_0RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6358_02 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RF_1LE0RF_0LC0LA_0RB0LD_1RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LF_1RE0LF_0RC0RA_0LB0RD_1LG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6358_03 : ~halts (TM_from_str "1RB---_1LC1LC_0RE1LD_1LB1LG_0RF1RE_0LA0LC_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RC_0LE1RD_1RB1RG_0LF1LE_0RA0RC_0RF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6358_04 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RC_0RF0LE_1LA1RB_0LG0RB_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LC_0LF0RE_1RA1LB_0RG0LB_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6358_05 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RF_1LE1LE_1LB0LC_0LA0RC_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LF_1RE1RE_1RB0RC_0RA0LC_1RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6358_06 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LA_0LD1RE_0RC1LF_1LF0RB_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RA_0RD1LE_0LC1RF_1RF0LB_0LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6358_07 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_0RA0LE_0LF1LF_0RD0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_0LA0RE_0RF1RF_0LD0RG_1LD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6358_08 : ~halts (TM_from_str "1RB---_1RC1RE_0LC1LD_0LE0RB_0RB1LF_0LG0LA_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_0RC1RD_0RE0LB_0LB1RF_0RG0RA_1LE0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6358_09 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1LF_1RF0LE_1LA1LD_0RB1LC_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD1RF_1LF0RE_1RA1RD_0LB1RC_1LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6358_10 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD0LF_1LB0RF_1LC0RA_0LB1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RE_1LD0RF_1RB0LF_1RC0LA_0RB1LG_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6358_11 : ~halts (TM_from_str "1RB0LB_1LC0RA_---0LD_1LE1RA_1RF1LB_1RA1RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LA_---0RD_1RE1LA_1LF1RB_1LA1LG_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6358_12 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0LG_1LE0LF_0RB0LF_1LA1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0RG_1RE0RF_0LB0RF_1RA1RA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6358_13 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LE_1LE1LG_0RB0LF_1LA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD1RE_1RE1RG_0LB0RF_1RA---_0LE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6358_14 : ~halts (TM_from_str "1RB0LC_1LB1RC_0LG1LD_0RB1LE_1RF0LA_0RF0RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LC_0RG1RD_0LB1RE_1LF0RA_0LF0LD_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6358_15 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RA1LB_1LE1RD_0RF0LB_---1RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_0LA1RB_1RE1LD_0LF0RB_---1LG_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6358_16 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG1LD_0LE1LE_0RA1LB_0RD1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RG1RD_0RE1RE_0LA1RB_0LD1LF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6358_17 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1RG_1LA1RF_0LD0RA_0LA1RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1LG_1RA1LF_0RD0LA_0RA1LF_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6358_18 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RE1RD_0RB0LG_0LF---_0LD1LD_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1LE1LD_0LB0RG_0RF---_0RD1RD_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6358_19 : ~halts (TM_from_str "1RB0LF_1RC1LC_1LD1RE_1LD1LE_1LA0RC_0LG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_1RD1LE_1RD1RE_1RA0LC_0RG---_0LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6358_20 : ~halts (TM_from_str "1RB0LG_0RC1LF_0RD0RB_1LE---_0LE1RA_0LG0LC_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_0LD0LB_1RE---_0RE1LA_0RG0RC_1LD1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6358_21 : ~halts (TM_from_str "1RB0RA_1RC---_0RD---_0RE0RD_1RF0LF_1LF0LG_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC---_0LD---_0LE0LD_1LF0RF_1RF0RG_0RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6358_22 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD0RC_0RA0LE_0LE1RB_1LF0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD0LC_0LA0RE_0RE1LB_1RF0RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6358_23 : ~halts (TM_from_str "1RB0RC_1LA1RB_0LG0LD_1LE---_0LF0RA_0RA1LC_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LB_0RG0RD_1RE---_0RF0LA_0LA1RC_1LF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6358_24 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RG1RD_0LF0LE_1RA1LF_0LE1LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LG1LD_0RF0RE_1LA1RF_0RE1RE_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
