(* CTL7D_1855.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1855) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1855_00 : ~halts (TM_from_str "1RB1RF_1LC1LE_0LD1LC_1RA0LG_---0LF_1RA0RD_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_0RD1RC_1LA0RG_---0RF_1LA0LD_1RD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1855_01 : ~halts (TM_from_str "1RB1RF_1LC1LE_0RA0LD_0LE0RF_0LB1LC_1RC0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_0LA0RD_0RE0LF_0RB1RC_1LC0LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1855_02 : ~halts (TM_from_str "1RB1RF_1LC1LE_0RA0LD_0LE0RG_0LB1LC_1RC0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_0LA0RD_0RE0LG_0RB1RC_1LC0LD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1855_03 : ~halts (TM_from_str "1RB1RF_1LC1LE_0RD0LB_1RF1RA_1RB1LB_1RG0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_0LD0RB_1LF1LA_1LB1RB_1LG0LD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1855_04 : ~halts (TM_from_str "1RB1RF_1LC1LE_1LD0LB_1LA0RF_0LG1RD_1LB1RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1RD0RB_1RA0LF_0RG1LD_1RB1LE_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1855_05 : ~halts (TM_from_str "1RB1RF_1LC1LE_1LD0LB_1LA0RF_1LG1RD_1LB1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1RD0RB_1RA0LF_1RG1LD_1RB1LE_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1855_06 : ~halts (TM_from_str "1RB1RF_1LC1LE_1LD0LD_1RA1LC_1RG0RD_---0LG_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1RD0RD_1LA1RC_1LG0LD_---0RG_0LD0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1855_07 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RA0RD_1LB1RE_1LB0LB_1RG0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LA0LD_1RB1LE_1RB0RB_1LG0LA_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1855_08 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RA0RD_1RC1RE_1LB0LB_1RG0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LA0LD_1LC1LE_1RB0RB_1LG0LA_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1855_09 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RB1LD_1LB1LA_1LG0RA_1LD0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LB1RD_1RB1RA_1RG0LA_1RD0LE_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1855_10 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RB1LD_1LB1LC_1LG0RA_1LD0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LB1RD_1RB1RC_1RG0LA_1RD0LE_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1855_11 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_1RA0RA_0LC0LF_0RB1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RB_1LA0LA_0RC0RF_0LB1LG_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1855_12 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_1RE0RE_1RA0RG_1RD---_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RB_1LE0LE_1LA0LG_1LD---_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1855_13 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LD_0RA0RF_1LC1RE_1LG1RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RD_0LA0LF_1RC1LE_1RG1LD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1855_14 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0RD_0RA0LB_1LD1LC_1LD0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0LD_0LA0RB_1RD1RC_1RD0LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1855_15 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LD0LD_0LE1LG_1LA1LE_0RA1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_0RD0RD_0RE1RG_1RA1RE_0LA1LA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1855_16 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LG1LD_1LE---_1RF1LC_1LB0RA_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_0RG1RD_1RE---_1LF1RC_1RB0LA_1RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1855_17 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RA0LD_1LE---_1LC1LE_1RG0RA_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_0LA0RD_1RE---_1RC1RE_1LG0LA_1LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1855_18 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RC1LD_1LE0LA_1RF0LD_1LG0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_0LC1RD_1RE0RA_1LF0RD_1RG0LA_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1855_19 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RE0LD_1LB1LD_---1RF_1RG0RC_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_0LE0RD_1RB1RD_---1LF_1LG0LC_1LA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1855_20 : ~halts (TM_from_str "1RB1RF_1LC1LF_1LD0LB_1RE1LG_1LD0RA_1LB0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1RD0RB_1LE1RG_1RD0LA_1RB0LE_1RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1855_21 : ~halts (TM_from_str "1RB1RF_1LC1LF_1LD0LD_1LE1LB_1LA0RG_1RE0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1RD0RD_1RE1RB_1RA0LG_1LE0LA_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1855_22 : ~halts (TM_from_str "1RB1RF_1LC1LF_1LE1LD_1LE0LA_1RF0LD_1LG0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1RE1RD_1RE0RA_1LF0RD_1RG0LA_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1855_23 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RB0LD_1LE---_1LC1LE_1RG0RA_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LB0RD_1RE---_1RC1RE_1LG0LA_1RB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1855_24 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RD0LB_1RA1RE_0RA---_1RG0RC_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LD0RB_1LA1LE_0LA---_1LG0LC_0RG1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
