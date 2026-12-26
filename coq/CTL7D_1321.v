(* CTL7D_1321.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1321) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1321_00 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_1RE0LE_1RB0LD_1RA0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LF_1LE0RE_1LB0RD_1LA0LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1321_01 : ~halts (TM_from_str "1RB0LC_0LA---_1RD0LD_1RE1LD_1RF0RG_1LF0RD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA---_1LD0RD_1LE1RD_1LF0LG_1RF0LD_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1321_02 : ~halts (TM_from_str "1RB0LC_0LA0RA_0RD0LB_1RE1RG_0LF1RD_1LA1LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LA_0LD0RB_1LE1LG_0RF1LD_1RA1RF_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1321_03 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD0RF_1LE1RA_1RD0LB_1RD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD0LF_1RE1LA_1LD0RB_1LD1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1321_04 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1LA_0LA0LE_1LA0LF_0LG---_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1RA_0RA0RE_1RA0RF_0RG---_0LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1321_05 : ~halts (TM_from_str "1RB0LC_0RC1LE_1RD0LF_1LB0RE_0LB1RA_0LE0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RE_1LD0RF_1RB0LE_0RB1LA_0RE0RG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1321_06 : ~halts (TM_from_str "1RB0LC_0RC1RA_1RD1LC_1LA1RE_0RF0RA_---0RG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_1LD1RC_1RA1LE_0LF0LA_---0LG_0LA0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1321_07 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD1LE_1RE1RA_1LF0RG_---0LG_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD1RE_1LE1LA_1RF0LG_---0RG_0RA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1321_08 : ~halts (TM_from_str "1RB0LC_0RC1RD_0LD1RG_1LE0LB_1RF0LE_1RB---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_0RD1LG_1RE0RB_1LF0RE_1LB---_0LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1321_09 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA1LF_0RE0RG_0LF---_1LC1LC_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_1RA1RF_0LE0LG_0RF---_1RC1RC_1LD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1321_10 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0RG_1LA0RA_0RB0RF_1RG---_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD0LG_1RA0LA_0LB0LF_1LG---_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1321_11 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD0LA_1LD0LE_0LF1RF_1RB1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1LD0RA_1RD0RE_0RF1LF_1LB1LG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1321_12 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LD_0RE1LA_1LF1RD_1LG0LD_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RD_0LE1RA_1RF1LD_1RG0RD_1LD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1321_13 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD0LF_1RE0RG_0RA1RA_1LE1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_1LD0RF_1LE0LG_0LA1LA_1RE1RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1321_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LA_1RE0RC_1RF0RA_0RG---_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0RA_1LE0LC_1LF0LA_0LG---_1RB1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1321_15 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD1LA_1LC0LF_1LF0RC_1LG1RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1LD1RA_1RC0RF_1RF0LC_1RG1LC_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1321_16 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LB---_1RF0LE_0LD1LA_0RD0RG_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_0RB---_1LF0RE_0RD1RA_0LD0LG_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1321_17 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA0LA_1RE0RF_0LD0RB_1RG---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA0RA_1LE0LF_0RD0LB_1LG---_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1321_18 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0LC_1LB1LD_1LE1RF_0RG1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD0RC_1RB1RD_1RE1LF_0LG1LB_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1321_19 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LA_0RB1LA_1RF1RG_1LA0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RA_0LB1RA_1LF1LG_1RA0LD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1321_20 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD1LC_0LE0LG_0RB---_0RD1RA_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD1RC_0RE0RG_0LB---_0LD1LA_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1321_21 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD1LG_0LE0LD_1RE0RF_1RB1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD1RG_0RE0RD_1LE0LF_1LB1LA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1321_22 : ~halts (TM_from_str "1RB0LC_1LC0LE_0RG0RD_1RF1LE_0LD1LB_1RA0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RE_0LG0LD_1LF1RE_0RD1RB_1LA0LA_0RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1321_23 : ~halts (TM_from_str "1RB0LC_1LC0LE_1RF0LD_1LE---_1LB0LB_0RG0RC_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RE_1LF0RD_1RE---_1RB0RB_0LG0LC_1RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1321_24 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LA1LD_1RE0LG_0RB0RF_0RD1RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1RA1RD_1LE0RG_0LB0LF_0LD1LF_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
