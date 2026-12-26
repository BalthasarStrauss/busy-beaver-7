(* CTL7D_1903.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1903) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1903_00 : ~halts (TM_from_str "1RB1RF_1LC1RF_1RD0LD_1RE0LC_1LD0RF_1LD1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_1LD0RD_1LE0RC_1RD0LF_1RD1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1903_01 : ~halts (TM_from_str "1RB1RF_1LC1RF_1RG0LD_1LE1LE_1RA0LB_0RC---_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_1LG0RD_1RE1RE_1LA0RB_0LC---_1LE0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1903_02 : ~halts (TM_from_str "1RB1RF_1LC1RF_1RG0LD_1LE1LE_1RA0LB_0RC---_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_1LG0RD_1RE1RE_1LA0RB_0LC---_1LE0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1903_03 : ~halts (TM_from_str "1RB1RF_1LC1RF_1RG0LD_1LE1LE_1RA0LB_0RC---_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_1LG0RD_1RE1RE_1LA0RB_0LC---_1LE0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1903_04 : ~halts (TM_from_str "1RB1RF_1LC1RG_---0LD_0LE1LG_1RD0LF_1RA0RA_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_---0RD_0RE1RG_1LD0RF_1LA0LA_1LF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1903_05 : ~halts (TM_from_str "1RB1RF_1LC1RG_0LC0RD_1RA0LE_0RF0LD_1LD1RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0RC0LD_1LA0RE_0LF0RD_1RD1LC_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1903_06 : ~halts (TM_from_str "1RB1RF_1LC1RG_0LD0LC_0RE1LA_1RE0RA_---0RB_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0RD0RC_0LE1RA_1LE0LA_---0LB_0RC1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1903_07 : ~halts (TM_from_str "1RB1RF_1LC1RG_0LD0LC_0RE1LD_1LF1LB_0RA1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0RD0RC_0LE1RD_1RF1RB_0LA1LA_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1903_08 : ~halts (TM_from_str "1RB1RF_1LC1RG_0LD0LC_0RE1LD_1RF1LB_0RA1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0RD0RC_0LE1RD_1LF1RB_0LA1LA_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1903_09 : ~halts (TM_from_str "1RB1RF_1LC1RG_0LD0LC_1LE0LE_1RA0RB_0RG---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0RD0RC_1RE0RE_1LA0LB_0LG---_1LA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1903_10 : ~halts (TM_from_str "1RB1RF_1LC1RG_0LD0LD_1LE1RA_1RF0LB_0RA0RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0RD0RD_1RE1LA_1LF0RB_0LA0LF_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1903_11 : ~halts (TM_from_str "1RB1RF_1LC1RG_0LD0LD_1LE1RE_1RA0LB_0RA1RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0RD0RD_1RE1LE_1LA0RB_0LA1LE_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1903_12 : ~halts (TM_from_str "1RB1RF_1LC1RG_0RA1LD_0LE0LF_1LC0LE_0RA0RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0LA1RD_0RE0RF_1RC0RE_0LA0LE_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1903_13 : ~halts (TM_from_str "1RB1RF_1LC1RG_0RD0LB_0RA1LE_1RA0RG_0RE---_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0LD0RB_0LA1RE_1LA0LG_0LE---_0RG0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1903_14 : ~halts (TM_from_str "1RB1RF_1LC1RG_0RD0LC_1LB0LE_1LF---_1RB1LD_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0LD0RC_1RB0RE_1RF---_1LB1RD_0LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1903_15 : ~halts (TM_from_str "1RB1RF_1LC1RG_0RD0LC_1LE1RD_1LB0RF_0LD0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0LD0RC_1RE1LD_1RB0LF_0RD0LA_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1903_16 : ~halts (TM_from_str "1RB1RF_1LC1RG_0RD0LC_1LE1RD_1LB0RF_1LE0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0LD0RC_1RE1LD_1RB0LF_1RE0LA_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1903_17 : ~halts (TM_from_str "1RB1RF_1LC1RG_0RD0LD_1LE1LD_0RA0LB_1RA0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0LD0RD_1RE1RD_0LA0RB_1LA0LC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1903_18 : ~halts (TM_from_str "1RB1RF_1LC1RG_1LD0LC_0LE0LD_1RE0LA_0RG---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1RD0RC_0RE0RD_1LE0RA_0LG---_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1903_19 : ~halts (TM_from_str "1RB1RF_1LC1RG_1LE0LD_0LC1LC_1RA0LB_1RE1LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1RE0RD_0RC1RC_1LA0RB_1LE1RF_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1903_20 : ~halts (TM_from_str "1RB1RF_1LC1RG_1LF0LD_0RE0LB_1RA0RB_0LD0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1RF0RD_0LE0RB_1LA0LB_0RD0LD_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1903_21 : ~halts (TM_from_str "1RB1RF_1LC1RG_1LF0RD_1LF0RE_1RC0LC_1LE0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1RF0LD_1RF0LE_1LC0RC_1RE0LA_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1903_22 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RD0LC_0LE0LF_0RA1LC_1RA1LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1LD0RC_0RE0RF_0LA1RC_1LA1RD_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1903_23 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RD0LC_0RE1RE_1LB0RF_1RC0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1LD0RC_0LE1LE_1RB0LF_1LC0RF_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1903_24 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RF0LD_1RE0LC_1LD---_0RA0LD_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1LF0RD_1LE0RC_1RD---_0LA0RD_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
