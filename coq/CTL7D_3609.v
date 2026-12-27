(* CTL7D_3609.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3609) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3609_00 : ~halts (TM_from_str "1RB0LB_1LA0RC_0RD1RG_0RA1LE_0LE1LF_1LA0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0LC_0LD1LG_0LA1RE_0RE1RF_1RA0RG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3609_01 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RD1RC_1LA0RE_1RF0RG_1LC0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_1LD1LC_1RA0LE_1LF0LG_1RC0RC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3609_02 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LG1LD_1LE0RF_1LA1LB_---0RC_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RG1RD_1RE0LF_1RA1RB_---0LC_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3609_03 : ~halts (TM_from_str "1RB0LB_1LC0RE_---0LD_1RE0LA_1RF0LG_1RB1RF_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_---0RD_1LE0RA_1LF0RG_1LB1LF_1RE1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3609_04 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LG1LD_1LE---_1RF1LE_1LC0RB_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RG1RD_1RE---_1LF1RE_1RC0LB_1RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3609_05 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RD0LD_1LA0RF_0RA0LG_1RE---_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LD0RD_1RA0LF_0LA0RG_1LE---_1RE1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3609_06 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RE0RD_---1RC_1LF1RG_0LA1LE_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LE0LD_---1LC_1RF1LG_0RA1RE_0LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3609_07 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RB1LD_1LE1LF_0LF0LG_0RA0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1LB1RD_1RE1RF_0RF0RG_0LA0RF_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3609_08 : ~halts (TM_from_str "1RB0LB_1LC1LF_0LA0RD_1RG1RE_0RB0RC_1RC0LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_0RA0LD_1LG1LE_0LB0LC_1LC0RC_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3609_09 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LA0LD_1RA0RB_1RF1LE_1LC0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0RA0RD_1LA0LB_1LF1RE_1RC0LG_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3609_10 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RG0LD_1RA0LA_0RF---_0LA1RC_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1LG0RD_1LA0RA_0LF---_0RA1LC_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3609_11 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0LC_1LE1LG_0RF---_1RA1RE_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0RD0RC_1RE1RG_0LF---_1LA1LE_0RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3609_12 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LA0LD_0RE1LC_1RC1RG_1RA1RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1RA0RD_0LE1RC_1LC1LG_1LA1LD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3609_13 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LF0LD_1LE1LA_1RF0LC_1RA0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_0RF0RD_1RE1RA_1LF0RC_1LA0RB_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3609_14 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RD1LB_0LA1RE_1RC1RF_---1LA_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LD1RB_0RA1LE_1LC1LF_---1RA_0LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3609_15 : ~halts (TM_from_str "1RB0LB_1RC---_1LD1LE_0LA1LC_1LC0RF_1RE1RG_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC---_1RD1RE_0RA1RC_1RC0LF_1LE1LG_1LF0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3609_16 : ~halts (TM_from_str "1RB0LB_1RC0LC_0LD0RG_0RG0LE_1LF1RE_1LA0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RC_0RD0LG_0LG0RE_1RF1LE_1RA0RB_1LA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3609_17 : ~halts (TM_from_str "1RB0LB_1RC0LC_1LD1RE_1LA1RE_0RC1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RC_1RD1LE_1RA1LE_0LC1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3609_18 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LA0RE_1RA1LF_0LD1RC_1LG1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RA0LE_1LA1RF_0RD1LC_1RG1RB_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3609_19 : ~halts (TM_from_str "1RB0LB_1RC0LD_1RD0RA_1LE1LB_1RF0LA_1RG0RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1LD0LA_1RE1RB_1LF0RA_1LG0LF_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3609_20 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD0RD_1RF1LE_1RF0LB_---0RG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD0LD_1LF1RE_1LF0RB_---0LG_1LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3609_21 : ~halts (TM_from_str "1RB0LB_1RC1LF_1LD0LE_0LA1LD_0LC0RA_0LG0LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1RD0RE_0RA1RD_0RC0LA_0RG0RA_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3609_22 : ~halts (TM_from_str "1RB0LB_1RC1RG_0RD---_1LE1LA_0LF0LC_0RC1LD_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_0LD---_1RE1RA_0RF0RC_0LC1RD_1RF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3609_23 : ~halts (TM_from_str "1RB0LB_1RC1RG_1RD0LF_1LE0RE_1RA1LC_0LA0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_1LD0RF_1RE0LE_1LA1RC_0RA0RC_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3609_24 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD1LA_0RE---_1RF0LG_1LC0RD_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0RG_1LD1RA_0LE---_1LF0RG_1RC0LD_1RE1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
