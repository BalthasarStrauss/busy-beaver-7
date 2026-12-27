(* CTL7D_5929.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5929) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5929_00 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RD_1LB1RD_0RC0LF_0LG1LE_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LD_1RB1LD_0LC0RF_0RG1RE_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5929_01 : ~halts (TM_from_str "1RB---_1RC1RA_0LD0RG_0LF1LE_1RG0LF_1RA1LC_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_0RD0LG_0RF1RE_1LG0RF_1LA1RC_1LF0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5929_02 : ~halts (TM_from_str "1RB---_1RC1RA_0RD1RG_0LE0LD_1LF0RA_0RE1LD_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_0LD1LG_0RE0RD_1RF0LA_0LE1RD_0RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5929_03 : ~halts (TM_from_str "1RB---_1RC1RD_0RD1RA_1RE0LA_1LF0RC_0LB0LG_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_0LD1LA_1LE0RA_1RF0LC_0RB0RG_0RE0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5929_04 : ~halts (TM_from_str "1RB0LA_0RC0RE_0LD1RE_1LA1RG_0RF---_1LG0RB_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LE_0RD1LE_1RA1LG_0LF---_1RG0LB_1LD1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5929_05 : ~halts (TM_from_str "1RB0LA_1LC0LB_0RD1LA_1RE0RC_1LF0RF_1RG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RB_0LD1RA_1LE0LC_1RF0LF_1LG0RC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5929_06 : ~halts (TM_from_str "1RB0LA_1LC1LG_---1LD_0RE0LB_1LA0RF_1RE1RF_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RG_---1RD_0LE0RB_1RA0LF_1LE1LF_0RA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5929_07 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD0RF_1LE1RD_0RG1LF_1RD0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD0LF_1RE1LD_0LG1RF_1LD0RE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5929_08 : ~halts (TM_from_str "1RB0LA_1RC1LG_1LD0RA_0RB1LE_0RC1LF_0LB0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RG_1RD0LA_0LB1RE_0LC1RF_0RB0RD_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5929_09 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0RD_1RE1LE_1LF0LE_0RG0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0LD_1LE1RE_1RF0RE_0LG0LA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5929_10 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1RD_1LE---_0RB1LF_1LA1LD_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1LD_1RE---_0LB1RF_1RA1RD_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5929_11 : ~halts (TM_from_str "1RB0LB_0RC0LF_1RD1RE_1LA0RE_1RC1LA_1LG0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RF_1LD1LE_1RA0LE_1LC1RA_1RG0RA_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5929_12 : ~halts (TM_from_str "1RB0LB_0RC0RE_0RD---_0RE1RF_1LC0LG_1LG1RF_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LE_0LD---_0LE1LF_1RC0RG_1RG1LF_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5929_13 : ~halts (TM_from_str "1RB0LB_0RC0RG_0RD1RE_1LE0LG_1LF---_0LF1RA_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LG_0LD1LE_1RE0RG_1RF---_0RF1LA_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5929_14 : ~halts (TM_from_str "1RB0LB_0RC1LG_0LD1RB_0RE1LA_1LF0RD_1LD---_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_0RD1LB_0LE1RA_1RF0LD_1RD---_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5929_15 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RA0LD_1LB1LF_1RA1RB_0LG---_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LA0RD_1RB1RF_1LA1LB_0RG---_1RD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5929_16 : ~halts (TM_from_str "1RB0LB_1LC1LF_1LG0RD_0LF0RE_0RD1RE_1LB1LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_1RG0LD_0RF0LE_0LD1LE_1RB1RC_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5929_17 : ~halts (TM_from_str "1RB0LB_1LC1RE_0RC0LD_0LE0LG_0RF1LD_1RA---_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0LC0RD_0RE0RG_0LF1RD_1LA---_0RC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5929_18 : ~halts (TM_from_str "1RB0LB_1LC1RE_0RE1LD_0LC0RF_1RF1LG_1RA0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0LE1RD_0RC0LF_1LF1RG_1LA0RD_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5929_19 : ~halts (TM_from_str "1RB0LC_0LC0RD_---1LA_0RE1RD_1LF1LG_1LE0RD_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LD_---1RA_0LE1LD_1RF1RG_1RE0LD_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5929_20 : ~halts (TM_from_str "1RB0LC_0LC1RA_0LF1LD_1LE1LG_1LC---_1RG0RG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LA_0RF1RD_1RE1RG_1RC---_1LG0LG_0LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5929_21 : ~halts (TM_from_str "1RB0LC_0LC1RA_0RA1LD_0LE0LF_1RA---_0LG1LF_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LA_0LA1RD_0RE0RF_1LA---_0RG1RF_1LC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5929_22 : ~halts (TM_from_str "1RB0LC_0RC0LD_1LD1RA_1LE0LF_0RA0LA_1LG0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RD_1RD1LA_1RE0RF_0LA0RA_1RG0LE_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5929_23 : ~halts (TM_from_str "1RB0LC_0RC0LD_1LD1RF_1LA1LE_0RC0RB_0RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RD_1RD1LF_1RA1RE_0LC0LB_0LA1LG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5929_24 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RB_1LE1LF_1LG0LF_0LE---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LB_1RE1RF_1RG0RF_0RE---_1LC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
