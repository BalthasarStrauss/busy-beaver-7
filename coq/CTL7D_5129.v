(* CTL7D_5129.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5129) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5129_00 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RF_0LA0LE_1LG1LD_1RB---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LF_0RA0RE_1RG1RD_1LB---_0RA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5129_01 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RF_0LA0LE_1RD1LD_0LG---_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LF_0RA0RE_1LD1RD_0RG---_0RB1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5129_02 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RF_0LA0LE_1RD1LD_1LF0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LF_0RA0RE_1LD1RD_1RF0LG_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5129_03 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD1RF_0RB1LE_1RA0LD_1LB0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD1LF_0LB1RE_1LA0RD_1RB0LD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5129_04 : ~halts (TM_from_str "1RB0LB_0LC---_1LF1RD_1RE0RE_1LC1RG_0LA0LE_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC---_1RF1LD_1LE0LE_1RC1LG_0RA0RE_0LD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5129_05 : ~halts (TM_from_str "1RB0LB_0RC---_0RD0LE_1RE0LA_1LF0LG_1LD1LE_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC---_0LD0RE_1LE0RA_1RF0RG_1RD1RE_0RE1LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5129_06 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD1RC_1LE0RA_0LA1LF_0LB---_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD1LC_1RE0LA_0RA1RF_0RB---_1RF1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5129_07 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD0RF_1LA1RA_0LG0LA_1RD1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RE_1RD0LF_1RA1LA_0RG0RA_1LD1LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5129_08 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD0RF_1LA1RA_1LG0LA_1RD1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RE_1RD0LF_1RA1LA_1RG0RA_1LD1LA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5129_09 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD0RD_1LE1RB_1RG1LA_0LE1RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LF_1RD0LD_1RE1LB_1LG1RA_0RE1LD_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5129_10 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LD0RA_0RE0LA_1RC1RF_0RA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RD0LA_0LE0RA_1LC1LF_0LA0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5129_11 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LD1LB_1RE0LF_0RG0RD_1LE---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RD1RB_1LE0RF_0LG0LD_1RE---_1LA0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5129_12 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE0LD_1RA0LC_1RF0LG_0RD0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE0RD_1LA0RC_1LF0RG_0LD0LE_1RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5129_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RA0LD_1LE0LD_1RF0LG_0RC0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LA0RD_1RE0RD_1LF0RG_0LC0LE_1RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5129_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RA0LD_1LE1RG_1RF0LG_0RC0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LA0RD_1RE1LG_1LF0RG_0LC0LE_1RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5129_15 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_0LE---_0LB0RG_0RA1RG_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_0RE---_0RB0LG_0LA1LG_0LC0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5129_16 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD1LA_---1LE_1RF0RA_1RG0RE_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_0LD1RA_---1RE_1LF0LA_1LG0LE_0RB1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5129_17 : ~halts (TM_from_str "1RB0LB_1RC0RA_0RD0RA_0LE0RE_1RF---_1LF0LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LA_0LD0LA_0RE0LE_1LF---_1RF0RG_1RB0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5129_18 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0RF_0LA1LB_0LA0LC_0RE1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1RD0LF_0RA1RB_0RA0RC_0LE1LG_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5129_19 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0RC_0LE1RB_---1LD_1LG0LA_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1LD0LC_0RE1LB_---1RD_1RG0RA_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5129_20 : ~halts (TM_from_str "1RB0LC_0LA0RE_0LD---_0LE1LG_1RF0RG_0RA0LB_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LE_0RD---_0RE1RG_1LF0LG_0LA0RB_1RA1RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5129_21 : ~halts (TM_from_str "1RB0LC_0LC0LG_1RD1LB_1RE---_0RA0RF_1RC0LC_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RG_1LD1RB_1LE---_0LA0LF_1LC0RC_1RC0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5129_22 : ~halts (TM_from_str "1RB0LC_0LC0LG_1RE0LD_0RB---_1RF0RC_1LB0RC_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RG_1LE0RD_0LB---_1LF0LC_1RB0LC_0RA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5129_23 : ~halts (TM_from_str "1RB0LC_0RC0RA_1RD0LF_1RE1RA_1LA0RG_1LA0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1LD0RF_1LE1LA_1RA0LG_1RA0RC_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5129_24 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA1LD_1RE1LG_1LF0RA_0LG1LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RA1RD_1LE1RG_1RF0LA_0RG1RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
