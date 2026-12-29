(* CTL7D_6472.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6472) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6472_00 : ~halts (TM_from_str "1RB1LE_0RC0LD_1RD0LF_0RE0RG_1LB1LC_0LA---_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1LD0RF_0LE0LG_1RB1RC_0RA---_0LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6472_01 : ~halts (TM_from_str "1RB1LE_0RC1RA_0RD1RE_1LE---_0LA1LF_0RG0LF_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LA_0LD1LE_1RE---_0RA1RF_0LG0RF_0RE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6472_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0LG_1LA1LB_1LD0LF_0LC0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD0RG_1RA1RB_1RD0RF_0RC0RF_---1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6472_03 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RE_0LE0LA_0LA1LA_1RG1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0LE_0RE0RA_0RA1RA_1LG1LD_---1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6472_04 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD1RB_0RF0LA_1RC0LD_0RE1RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD1LB_0LF0RA_1LC0RD_0LE1LC_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6472_05 : ~halts (TM_from_str "1RB1LF_0LC0LD_---1LA_1RG1LE_1RA0LB_0RD1RF_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RD_---1RA_1LG1RE_1LA0RB_0LD1LF_1RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6472_06 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD---_0LD1RA_1LG1RC_0RB0RF_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD---_0RD1LA_1RG1LC_0LB0LF_1RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6472_07 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD1RE_0LE1RG_1RF1RC_1LA0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_0LD1LE_0RE1LG_1LF1LC_1RA0RF_---0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6472_08 : ~halts (TM_from_str "1RB1LF_1RC1LE_1LD---_1LD0LE_0LE1RA_0RG0RF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1RD---_1RD0RE_0RE1LA_0LG0LF_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6472_09 : ~halts (TM_from_str "1RB1LG_0LC0RF_---1LD_1LE0LD_1RE0LB_1RA1RG_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_---1RD_1RE0RD_1LE0RB_1LA1LG_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6472_10 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LA_1LE1RD_0LF1LC_1LC---_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RA_1RE1LD_0RF1RC_1RC---_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6472_11 : ~halts (TM_from_str "1RB1LG_0RC0LE_1LD---_0LD1RA_1LE1RF_1LD0LE_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1RD---_0RD1LA_1RE1LF_1RD0RE_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6472_12 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LA0LD_1LE---_0LB0LC_1RB1RE_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RA0RD_1RE---_0RB0RC_1LB1LE_0LF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6472_13 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LE1LA_1RB1LB_1RB0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1LE0RD_1RE1RA_1LB1RB_1LB0LA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6472_14 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LC0RD_1RE0RG_1RF---_1LG0LF_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RB_0RC0LD_1LE0LG_1LF---_1RG0RF_0LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6472_15 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LD0LD_1LA1LC_1LF0RF_1LG1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RD0RD_1RA1RC_1RF0LF_1RG1RA_---1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6472_16 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LD0LD_1LA1LC_1LF1RG_1LF1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RD0RD_1RA1RC_1RF1LG_1RF1RD_---0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6472_17 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LD0LC_0RD0RA_0LG1LF_1RD1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1RD0RC_0LD0LA_0RG1RF_1LD1RE_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6472_18 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD0RF_0RA0LE_1LG0LD_1LE1RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LF_1RD0LF_0LA0RE_1RG0RD_1RE1LC_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6472_19 : ~halts (TM_from_str "1RB1RB_1LC0RC_1LE1LD_0RB0LE_0LF1RA_0RA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LC_1RE1RD_0LB0RE_0RF1LA_0LA1RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6472_20 : ~halts (TM_from_str "1RB1RB_1RC1RA_1LD1LC_0RE0LD_1RF0RG_1RA1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LA_1RD1RC_0LE0RD_1LF0LG_1LA1LE_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6472_21 : ~halts (TM_from_str "1RB1RC_0LA1LF_0LD---_0RD1RE_1LB1RF_1LG0RE_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RF_0RD---_0LD1LE_1RB1LF_1RG0LE_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6472_22 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LD0LB_1LE1LC_0RF---_1RF0RA_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_1RD0RB_1RE1RC_0LF---_1LF0LA_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6472_23 : ~halts (TM_from_str "1RB1RD_0LC---_0LD1LD_0RE0LG_0LA0RF_1RE0LC_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC---_0RD1RD_0LE0RG_0RA0LF_1LE0RC_1RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6472_24 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RA1LB_0RE1RA_1RC---_1RC0LG_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0LA1RB_0LE1LA_1LC---_1LC0RG_0RF0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
