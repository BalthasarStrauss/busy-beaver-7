(* CTL7D_459.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 459) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_459_00 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0LE_1RE0RG_1LA0RE_1LC1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0RE_1LE0LG_1RA0LE_1RC1RC_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_459_01 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0LE_1RE0RG_1LA0RE_1LC1LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0RE_1LE0LG_1RA0LE_1RC1RC_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_459_02 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0LE_1RE0RG_1LA0RG_1LC1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0RE_1LE0LG_1RA0LG_1RC1RC_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_459_03 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0LE_1RE1RG_1LA0RE_1LC1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0RE_1LE1LG_1RA0LE_1RC1RC_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_459_04 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0LE_1RE1RG_1LA0RE_1LC1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0RE_1LE1LG_1RA0LE_1RC1RC_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_459_05 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0LE_1RE1RG_1LA1RG_1LC1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0RE_1LE1LG_1RA1LG_1RC1RC_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_459_06 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RB_1RE---_1LA1LG_1RD1LE_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LB_1LE---_1RA1RG_1LD1RE_0RA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_459_07 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RB_1RE0RG_1LA0LE_1RF1LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LB_1LE0LG_1RA0RE_1LF1RE_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_459_08 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RF_1RE1RG_1LF1LF_1LA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LF_1LE1LG_1RF1RF_1RA0RE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_459_09 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RG_0RE0LB_1LF---_1LA0LD_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LG_0LE0RB_1RF---_1RA0RD_1LA1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_459_10 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RG_1LE0RE_1LF0LE_0LB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LG_1RE0LE_1RF0RE_0RB0RE_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_459_11 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1RA_1RE0RD_1LB1RG_1LA0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD1LA_1LE0LD_1RB1LG_1RA0RA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_459_12 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1RC_1LE0RG_1LG0LF_1LA0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD1LC_1RE0LG_1RG0RF_1RA0RA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_459_13 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD1LC_---0RE_1RF1RA_1LA1LG_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0RD1RC_---0LE_1LF1LA_1RA1RG_0RA1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_459_14 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD1LC_1LA0RE_1RD1RA_0RC1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0RD1RC_1RA0LE_1LD1LA_0LC1RG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_459_15 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD1LC_1LA0RE_1RD1RA_1LA1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0RD1RC_1RA0LE_1LD1LA_1RA1RG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_459_16 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0LD_0LE0RG_1RF1LD_1LA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD0RD_0RE0LG_1LF1RD_1RA0RC_1LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_459_17 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RE_1LE0LD_1RA0LA_0LG1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD0LE_1RE0RD_1LA0RA_0RG1LD_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_459_18 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0LC_1RF1LE_0LC0LA_1LG0RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0RC_1LF1RE_0RC0RA_1RG0LF_0LB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_459_19 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0LC_1RF1LE_0LC0LA_1LG0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0RC_1LF1RE_0RC0RA_1RG0LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_459_20 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RD_0LG0LE_1LA1LF_0LD1LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0LD_0RG0RE_1RA1RF_0RD1RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_459_21 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RF_0RA0LE_0LD0LC_1RD0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0LF_0LA0RE_0RD0RC_1LD0LG_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_459_22 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD---_0RE0RA_0LE1LA_1LD0LG_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD---_0LE0LA_0RE1RA_1RD0RG_0RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_459_23 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RA_0LE1LG_---1RF_1LA1LD_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LA_0RE1RG_---1LF_1RA1RD_1LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_459_24 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RA_0RE1LF_1RF---_1LA0LG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LA_0LE1RF_1LF---_1RA0RG_1RA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
