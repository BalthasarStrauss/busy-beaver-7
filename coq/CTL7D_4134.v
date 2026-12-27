(* CTL7D_4134.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4134) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4134_00 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LG1LD_1LA0RC_0RA1RF_0RC---_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LE_1RG1RD_1RA0LC_0LA1LF_0LC---_0RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4134_01 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LE0RD_0RB0LD_1LD1RE_0RB1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LF_1RE0LD_0LB0RD_1RD1LE_0LB1LA_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4134_02 : ~halts (TM_from_str "1RB0RG_0LC1LE_---0LD_1LA1LB_0RE0LF_1LG1LG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RE_---0RD_1RA1RB_0LE0RF_1RG1RG_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4134_03 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LD_0RE1LA_1LF1RD_1RF1LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD0RD_0LE1RA_1RF1LD_1LF1RG_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4134_04 : ~halts (TM_from_str "1RB0RG_0RC0LC_1LD0LF_0LE---_1LB1LE_1RA1LF_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RC_1RD0RF_0RE---_1RB1RE_1LA1RF_1RB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4134_05 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD0LF_1RE1LF_1LF---_1RG1LB_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1LD0RF_1LE1RF_1RF---_1LG1RB_1LA1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4134_06 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD---_1LE1RF_1RD0LB_0RA0LG_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD---_1RE1LF_1LD0RB_0LA0RG_0RB0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4134_07 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD1LD_1RE1LF_1LB1RA_1RD0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD1RD_1LE1RF_1RB1LA_1LD0RD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4134_08 : ~halts (TM_from_str "1RB0RG_0RC0LG_0RD1LA_1LE0LE_0LD0LF_1RF0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RG_0LD1RA_1RE0RE_0RD0RF_1LF0LA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4134_09 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD0RD_0LE0LC_1LA0LF_1LC---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD0LD_0RE0RC_1RA0RF_1RC---_0LE0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4134_10 : ~halts (TM_from_str "1RB0RG_0RC1LA_0LD---_1LE1RD_1RA0LF_1LD1LF_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RA_0RD---_1RE1LD_1LA0RF_1RD1RF_0LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4134_11 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD0LE_1RE0LC_1RA1LC_0RE1RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RF_1RD0RE_1LE0RC_1LA1RC_0LE1LF_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4134_12 : ~halts (TM_from_str "1RB0RG_0RC1RC_1LD1RA_0LE0RD_1RF0LF_0RC1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LC_1RD1LA_0RE0LD_1LF0RF_0LC1RE_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4134_13 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0RC_0LE---_1RG0LF_1LE1RD_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD0LC_0RE---_1LG0RF_1RE1LD_1LA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4134_14 : ~halts (TM_from_str "1RB0RG_1LB1RC_0LD1RD_1LE0RA_0LA0LF_0LA0RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1LC_0RD1LD_1RE0LA_0RA0RF_0RA0LC_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4134_15 : ~halts (TM_from_str "1RB0RG_1LC---_0RA1LD_0LE0LE_1LF0LD_1RG1RC_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0LA1RD_0RE0RE_1RF0RD_1LG1LC_0LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4134_16 : ~halts (TM_from_str "1RB0RG_1LC0LD_0RG1RB_1RA1RE_0LF---_0LB1LF_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_0LG1LB_1LA1LE_0RF---_0RB1RF_1LD0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4134_17 : ~halts (TM_from_str "1RB0RG_1LC0LE_---1RD_1RA1LB_0LF1LD_1RG0LF_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_---1LD_1LA1RB_0RF1RD_1LG0RF_1RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4134_18 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD1LB_0LE1RF_0RF0LE_1LA---_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RD1RB_0RE1LF_0LF0RE_1RA---_0LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4134_19 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB1LD_1RE0LC_0LC0RF_1RC0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LB1RD_1LE0RC_0RC0LF_1LC0RE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4134_20 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA0LD_0LE0LF_1RC0RA_0LB0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1LA0RD_0RE0RF_1LC0LA_0RB0RC_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4134_21 : ~halts (TM_from_str "1RB0RG_1LC0RF_---0LD_1RE0LE_1RF1LB_1LG0LA_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_---0RD_1LE0RE_1LF1RB_1RG0RA_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4134_22 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RC1LD_1LE---_1RE0LB_1RF0RA_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0LC1RD_1RE---_1LE0RB_1LF0LA_1RG0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4134_23 : ~halts (TM_from_str "1RB0RG_1LC1LA_1RD0RD_0LE1LD_1RF0LF_0RB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RA_1LD0LD_0RE1RD_1LF0RF_0LB1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4134_24 : ~halts (TM_from_str "1RB0RG_1LC1LD_0LE0LD_0LB1RE_0RF0RA_0RD0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_0RE0RD_0RB1LE_0LF0LA_0LD0RB_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
