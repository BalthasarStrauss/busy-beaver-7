(* CTL7D_1000.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1000) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1000_00 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_0LE1LG_1LF0LF_1LA0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD1LB_0RE1RG_1RF0RF_1RA0RD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1000_01 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LD0RE_0LE0LG_1RF1LE_---1RC_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LC_1RD0LE_0RE0RG_1LF1RE_---1LC_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1000_02 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LD0RE_1LE0LG_1RF1LE_---1RC_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LC_1RD0LE_1RE0RG_1LF1RE_---1LC_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1000_03 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LD0RE_1RE0LG_1RF1LE_---1RC_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LC_1RD0LE_1LE0RG_1LF1RE_---1LC_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1000_04 : ~halts (TM_from_str "1RB1LD_0RC0RC_1RD0LF_1RE1LG_1RF0RA_0LD---_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LC_1LD0RF_1LE1RG_1LF0LA_0RD---_1RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1000_05 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LA0LE_1RC0RF_---1LF_1LA0RG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LD_1RA0RE_1LC0LF_---1RF_1RA0LG_0LA1LC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1000_06 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LA0RE_1LE0RG_1LC0LF_1LC---_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LD_1RA0LE_1RE0LG_1RC0RF_1RC---_0LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1000_07 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LD0RD_1LE0LA_1LA1LF_1LA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LD_1RD0LD_1RE0RA_1RA1RF_1RA0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1000_08 : ~halts (TM_from_str "1RB1LD_0RC0RE_0LD---_1LA0LG_0RA1RF_0RD1LD_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_0RD---_1RA0RG_0LA1LF_0LD1RD_0RF1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1000_09 : ~halts (TM_from_str "1RB1LD_0RC0RE_0LD1RB_1LA0LC_0LG0RF_0RG1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_0RD1LB_1RA0RC_0RG0LF_0LG1LA_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1000_10 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD0RA_0LA1LC_1RC0LF_1LE0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RD0LA_0RA1RC_1LC0RF_1RE0RG_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1000_11 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD0RF_1LA0LC_---1RD_1RG0LA_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RD0LF_1RA0RC_---1LD_1LG0RA_1RC1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1000_12 : ~halts (TM_from_str "1RB1LD_0RC0RE_1RD0LE_1LA0LF_1RB1LE_---0LG_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1LD0RE_1RA0RF_1LB1RE_---0RG_1RE1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1000_13 : ~halts (TM_from_str "1RB1LD_0RC0RE_1RD0LF_1LA1RG_1LF0LA_0RA1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1LD0RF_1RA1LG_1RF0RA_0LA1RA_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1000_14 : ~halts (TM_from_str "1RB1LD_0RC0RE_1RD0LF_1RE1RG_1LF0RA_1RE0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1LD0RF_1LE1LG_1RF0LA_1LE0RC_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1000_15 : ~halts (TM_from_str "1RB1LD_0RC0RF_0LD0LE_1RE0LD_1LA1LC_1RG0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_0RD0RE_1LE0RD_1RA1RC_1LG0LA_---1LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1000_16 : ~halts (TM_from_str "1RB1LD_0RC0RF_0LD1RF_1RE0LE_1LA1LE_0LG0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_0RD1LF_1LE0RE_1RA1RE_0RG0LD_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1000_17 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LC0LA_1LA0LE_0LA1LD_0RG0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_1RC0RA_1RA0RE_0RA1RD_0LG0LA_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1000_18 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LC0LA_1LG0LE_0LA0LF_0RA0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_1RC0RA_1RG0RE_0RA0RF_0LA0LE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1000_19 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LC0LA_1LG0LE_1LB0LF_0RA0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_1RC0RA_1RG0RE_1RB0RF_0LA0LE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1000_20 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD---_0LE1LG_0RF0LD_1LA1RB_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_1RD---_0RE1RG_0LF0RD_1RA1LB_1RE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1000_21 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD0RA_0LE0LG_0RG0LF_1LC0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_1RD0LA_0RE0RG_0LG0RF_1RC0RA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1000_22 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD0RF_1LE0LG_1LF1RF_1RC0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_1RD0LF_1RE0RG_1RF1LF_1LC0RA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1000_23 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD1LF_1RD1LE_1LA0LA_1RB0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_1RD1RF_1LD1RE_1RA0RA_1LB0RG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1000_24 : ~halts (TM_from_str "1RB1LD_0RC0RG_0LD---_1LE1LA_1RF0LD_1RA0RD_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LG_0RD---_1RE1RA_1LF0RD_1LA0LD_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
