(* CTL7D_407.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 407) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_407_00 : ~halts (TM_from_str "1RB0LF_1LC0RC_0RA1LD_0LE0LC_1LA0LA_1RC1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_0LA1RD_0RE0RC_1RA0RA_1LC1RG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_407_01 : ~halts (TM_from_str "1RB0LF_1LC0RC_0RA1LD_0LE0LC_1LF0LA_1RC0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_0LA1RD_0RE0RC_1RF0RA_1LC0RG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_407_02 : ~halts (TM_from_str "1RB0LF_1LC0RC_0RA1RD_1LA0RE_1LF0LG_0LD0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_0LA1LD_1RA0LE_1RF0RG_0RD0RE_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_407_03 : ~halts (TM_from_str "1RB0LF_1LC0RC_0RD1RC_1LE0LD_0LA1LD_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_0LD1LC_1RE0RD_0RA1RD_1LG1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_407_04 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RB1RD_1RF1LE_---1LA_1RG0LG_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LB1LD_1LF1RE_---1RA_1LG0RG_0RE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_407_05 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RD1LA_1LE1RD_---1LB_0LC1LG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LD1RA_1RE1LD_---1RB_0RC1RG_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_407_06 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RD1LA_1RE0LG_1RA---_0LD0LA_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LD1RA_1LE0RG_1LA---_0RD0RA_0RE0LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_407_07 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RD1LA_1RE1LB_1RA---_0LG0LA_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LD1RA_1LE1RB_1LA---_0RG0RA_1LE1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_407_08 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE0LD_1LA0LA_1LE0RF_1RB0LG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE0RD_1RA0RA_1RE0LF_1LB0RG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_407_09 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE0LD_1LB1LD_---0RA_1RF0RG_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE0RD_1RB1RD_---0LA_1LF0LG_0LB1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_407_10 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE1LD_0LB0LG_1LF0RA_1RC0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE1RD_0RB0RG_1RF0LA_1LC0RD_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_407_11 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE1LD_0LB1LF_1LF0RA_1RG0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE1RD_0RB1RF_1RF0LA_1LG0RD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_407_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_---1LA_0LA1RE_1RB0LB_1LG1LA_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_---1RA_0RA1LE_1LB0RB_1RG1RA_0LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_407_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_---1LA_0RA0LE_1LA0LG_1RD1LF_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_---1RA_0LA0RE_1RA0RG_1LD1RF_0LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_407_14 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LA1LA_0RG0RE_1LB1RE_0LG0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RA1RA_0LG0LE_1RB1LE_0RG0RD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_407_15 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LA1LA_1LG0RE_1LB1RE_0LG0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RA1RA_1RG0LE_1RB1LE_0RG0RD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_407_16 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LA1LA_1RE0RE_1LB1RE_1LG0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RA1RA_1LE0LE_1RB1LE_1RG0RD_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_407_17 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RF1RB_1LE1RC_0LA0LB_1RD0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0LF1LB_1RE1LC_0RA0RB_1LD0LG_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_407_18 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0LF0RE_1LB1RG_0RA1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_0RF0LE_1RB1LG_0LA1LB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_407_19 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0RB_1RE1RA_1RF---_1RG0LC_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0LB_1LE1LA_1LF---_1LG0RC_0RF1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_407_20 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0RB_1RE1RA_1RF---_1RG0LC_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0LB_1LE1LA_1LF---_1LG0RC_1RD1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_407_21 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LB_1RE0RE_0LE1RB_1LG0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RB_1LE0LE_0RE1LB_1RG0LC_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_407_22 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0RA1RE_1RF0RA_0LC0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0LA1LE_1LF0LA_0RC0LG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_407_23 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0RG1RE_1LC0RA_0LC1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0LG1LE_1RC0LA_0RC1LF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_407_24 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_1RG1RE_1LC0RA_0LC1RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_1LG1LE_1RC0LA_0RC1LF_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
