(* CTL7D_6768.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6768) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6768_00 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD1RB_0LE0LG_1LA0LF_0RD1LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LB_1RD1LB_0RE0RG_1RA0RF_0LD1RC_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6768_01 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD1RE_0LA0LB_0RA1RC_0LG0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD1LE_0RA0RB_0LA1LC_0RG0LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6768_02 : ~halts (TM_from_str "1RB0LC_0RC1LF_0LD0RD_1LE0LG_0RB1LC_0RF1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RF_0RD0LD_1RE0RG_0LB1RC_0LF1LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6768_03 : ~halts (TM_from_str "1RB0LC_1LA0LC_1RD1LG_0RD1RE_0RF---_0LG0LD_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RC_1LD1RG_0LD1LE_0LF---_0RG0RD_1LB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6768_04 : ~halts (TM_from_str "1RB0LC_1LA0RA_1RD0LE_0RE---_0LC1RF_0RG0RB_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LA_1LD0RE_0LE---_0RC1LF_0LG0LB_0RA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6768_05 : ~halts (TM_from_str "1RB0LC_1LA0RA_1RD0LE_0RE---_0LC1RF_0RG0RB_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LA_1LD0RE_0LE---_0RC1LF_0LG0LB_1RE0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6768_06 : ~halts (TM_from_str "1RB0LC_1LA0RC_0RD0LE_1LE1RD_0LF0RG_1LA0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_0LD0RE_1RE1LD_0RF0LG_1RA0RB_---0LF") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6768_07 : ~halts (TM_from_str "1RB0LC_1LA1LD_0RD0LA_1RE1RF_1RB1RC_1RG0RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_0LD0RA_1LE1LF_1LB1LC_1LG0LB_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6768_08 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD0LD_1RB1RE_0RF1RG_0RA1RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LC_1LD0RD_1LB1LE_0LF1LG_0LA1LC_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6768_09 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_0RE1RF_---1RF_0RG1RB_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RC_0LE1LF_---1LF_0LG1LB_1LB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6768_10 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LD_0RB1LG_1RF0RC_1LG---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RD_0LB1RG_1LF0LC_1RG---_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6768_11 : ~halts (TM_from_str "1RB0LC_1LB1LC_1RA1RD_1RA0RE_---0RF_0RB0LG_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RC_1LA1LD_1LA0LE_---0LF_0LB0RG_0RG1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6768_12 : ~halts (TM_from_str "1RB0LC_1LC0LA_0RG1LD_1LE0LD_1RF---_1LC1RG_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RA_0LG1RD_1RE0RD_1LF---_1RC1LG_1RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6768_13 : ~halts (TM_from_str "1RB0LC_1LC0LD_0LA0LD_1RE1LA_0RE1RF_0RG---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_0RA0RD_1LE1RA_0LE1LF_0LG---_0RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6768_14 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RE1LD_0RB1LF_1RA---_0LG0LC_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1LE1RD_0LB1RF_1LA---_0RG0RC_0RA0RB") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6768_15 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LB_1RF0RE_1RB---_1RG0RA_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA0RB_1LF0LE_1LB---_1LG0LA_1LB0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6768_16 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LB_1RF1RE_0LF---_1RG0RA_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA0RB_1LF1LE_0RF---_1LG0LA_1LB0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6768_17 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RD0LD_0LB1LA_1RF0LE_0RB1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LD0RD_0RB1RA_1LF0RE_0LB1LG_1LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6768_18 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LC0LD_1RE1RD_1RA1LB_---0RG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RC0RD_1LE1LD_1LA1RB_---0LG_0LC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6768_19 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RB0LD_0LC1LE_1LF0RE_1LA1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LB0RD_0RC1RE_1RF0LE_1RA1RG_1RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6768_20 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LD0LD_1LA1LD_1RA0RF_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RD0RD_1RA1RD_1LA0LF_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6768_21 : ~halts (TM_from_str "1RB0LC_1RC---_0LD1LE_0RA1LD_0RF1RE_1RG0LE_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_0RD1RE_0LA1RD_0LF1LE_1LG0RE_1LD1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6768_22 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LA0RD_0LB1RF_1LE1LB_0RG0RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_1RA0LD_0RB1LF_1RE1RB_0LG0LF_---1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6768_23 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD1RB_0LA1LC_0LA0RF_0RG1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_1RD1LB_0RA1RC_0RA0LF_0LG1LE_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6768_24 : ~halts (TM_from_str "1RB0LC_1RC1LF_1RD1RG_1LE1RE_---0RB_1RB1LG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RF_1LD1LG_1RE1LE_---0LB_1LB1RG_0RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
