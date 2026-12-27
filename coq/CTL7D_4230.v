(* CTL7D_4230.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4230) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4230_00 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD---_1RA0LE_1LG1LD_0RD0LD_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_1RD---_1LA0RE_1RG1RD_0LD0RD_0LE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4230_01 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RF_1RA0LE_1RA0LF_1RD1LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1LF_1LA0RE_1LA0RF_1LD1RE_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4230_02 : ~halts (TM_from_str "1RB1RF_1RC1LB_1LD1RE_1LA0LD_1RB0RB_---1LG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1RD1LE_1RA0RD_1LB0LB_---1RG_0RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4230_03 : ~halts (TM_from_str "1RB1RG_0LB1RC_1RD1RA_1LE0RF_0RC0LF_1LD0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1LC_1LD1LA_1RE0LF_0LC0RF_1RD0RF_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4230_04 : ~halts (TM_from_str "1RB1RG_0LC---_0RF1LD_1LE0LD_1LB1LE_1RA1LF_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_0LF1RD_1RE0RD_1RB1RE_1LA1RF_1LF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4230_05 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RE0LD_1LC1LD_0RF0RA_1LC1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LC_1LE0RD_1RC1RD_0LF0LA_1RC1LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4230_06 : ~halts (TM_from_str "1RB1RG_0LC0RF_---1LD_1LE0LD_0LF0RC_1RA0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_---1RD_1RE0RD_0RF0LC_1LA0RF_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4230_07 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1RD_1LE0LD_1LF0LC_1RB---_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD1LD_1RE0RD_1RF0RC_1LB---_1LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4230_08 : ~halts (TM_from_str "1RB1RG_0RC1LB_0LD0LC_1LE0LB_1RA0LF_1LC0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RB_0RD0RC_1RE0RB_1LA0RF_1RC0RB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4230_09 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LC1RD_1LE0LE_1RF0LD_0RA0RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RC1LD_1RE0RE_1LF0RD_0LA0LD_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4230_10 : ~halts (TM_from_str "1RB1RG_0RC1RB_1RD1RA_1LE1LD_0LF0LE_0RA1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LB_1LD1LA_1RE1RD_0RF0RE_0LA1LD_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4230_11 : ~halts (TM_from_str "1RB1RG_1LB0LC_0LD0RB_0RE0LD_1RF0LB_0RA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_0RD0LB_0LE0RD_1LF0RB_0LA---_0LE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4230_12 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD1LC_1RE0LD_1RA1RF_---0LA_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1RD1RC_1LE0RD_1LA1LF_---0RA_0LD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4230_13 : ~halts (TM_from_str "1RB1RG_1LC0LE_0LD0LC_1RD1LB_0LF1LF_1RA1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0RD0RC_1LD1RB_0RF1RF_1LA1LA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4230_14 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE1RD_1LB0LD_0RB1RF_0RD1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE1LD_1RB0RD_0LB1LF_0LD1LC_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4230_15 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0RD_1LD1RC_1LF0LF_0RB0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0LD_1RD1LC_1RF0RF_0LB0RE_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4230_16 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RF0LD_1RE0LE_1LB0LC_1RB1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0LF0RD_1LE0RE_1RB0RC_1LB1LA_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4230_17 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_1LE---_1LA0LG_1RB0RB_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RE0RD_1RE---_1RA0RG_1LB0LB_0RB0LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4230_18 : ~halts (TM_from_str "1RB1RG_1LC1LA_1LA1RD_0RC1LE_---0LF_1RD0LD_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_1RA1LD_0LC1RE_---0RF_1LD0RD_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4230_19 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD0LC_0LB1RE_0RF1RF_1RA1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0LD0RC_0RB1LE_0LF1LF_1LA1LE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4230_20 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RE0LD_1RC0LF_0RA1RA_1RD1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_1LE0RD_1LC0RF_0LA1LA_1LD1RD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4230_21 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RC0RD_1RA1RE_1LF---_0LB1LF_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1LC0LD_1LA1LE_1RF---_0RB1RF_0RF0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4230_22 : ~halts (TM_from_str "1RB1RG_1LC1RA_---0LD_0RA1LE_0RE1LF_1LG1RC_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_---0RD_0LA1RE_0LE1RF_1RG1LC_0LC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4230_23 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LE0LD_1RE1LE_1RF0LC_1RA0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_0RE0RD_1LE1RE_1LF0RC_1LA0LE_1LF---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4230_24 : ~halts (TM_from_str "1RB1RG_1LC1RD_1RD1RC_1LE0RA_1RF0LF_1LC0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_1LD1LC_1RE0LA_1LF0RF_1RC0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
