(* CTL7D_1372.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1372) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1372_00 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LD0RF_1LE0LD_1RC1RE_1RA---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RG_1RD0LF_1RE0RD_1LC1LE_1LA---_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1372_01 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LD1RE_1RA1LE_0RC1RF_---0LB_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RG_1RD1LE_1LA1RE_0LC1LF_---0RB_1LG0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1372_02 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LD1RF_0LE0LD_1RF1RB_0RA---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RG_1RD1LF_0RE0RD_1LF1LB_0LA---_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1372_03 : ~halts (TM_from_str "1RB1RA_1RC1RB_1LD0LD_1RE1LC_0RA1RF_---0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LB_1RD0RD_1LE1RC_0LA1LF_---0LG_0LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1372_04 : ~halts (TM_from_str "1RB1RA_1RC1RB_1LD1RG_1LE0LE_1RF0LD_0RC0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LB_1RD1LG_1RE0RE_1LF0RD_0LC0LD_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1372_05 : ~halts (TM_from_str "1RB1RA_1RC1RC_1LD0LE_0RF1LE_1LD1LC_---1RG_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LC_1RD0RE_0LF1RE_1RD1RC_---1LG_0LF1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1372_06 : ~halts (TM_from_str "1RB1RA_1RC1RD_1LD0RB_0RF0LE_0LC0LD_1RG1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LD_1RD0LB_0LF0RE_0RC0RD_1LG1LF_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1372_07 : ~halts (TM_from_str "1RB1RA_1RC1RD_1LD0RG_0RA0LE_1RD1LF_1LC1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LD_1RD0LG_0LA0RE_1LD1RF_1RC1RE_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1372_08 : ~halts (TM_from_str "1RB1RA_1RC1RD_1LD0RG_1LF1LE_1RA0RF_0LA0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LD_1RD0LG_1RF1RE_1LA0LF_0RA0RD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1372_09 : ~halts (TM_from_str "1RB1RA_1RC1RD_1LD1RE_1LF0LC_0LE0RA_0LG1LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LD_1RD1LE_1RF0RC_0RE0LA_0RG1RD_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1372_10 : ~halts (TM_from_str "1RB1RA_1RC1RD_1RD1RF_0LD0LE_1RD1LF_1RG1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LD_1LD1LF_0RD0RE_1LD1RF_1LG1RE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1372_11 : ~halts (TM_from_str "1RB1RA_1RC1RE_0RD1RG_0LE1LF_0LF0RA_0RA0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LE_0LD1LG_0RE1RF_0RF0LA_0LA0RD_1RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1372_12 : ~halts (TM_from_str "1RB1RA_1RC1RE_1LD0LA_0LE1LE_1LF0LD_1LG0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LE_1RD0RA_0RE1RE_1RF0RD_1RG0LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1372_13 : ~halts (TM_from_str "1RB1RA_1RC1RE_1LD0RB_1LF0LE_1RG0LC_1RA1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LE_1RD0LB_1RF0RE_1LG0RC_1LA1RC_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1372_14 : ~halts (TM_from_str "1RB1RA_1RC1RE_1LD1LE_0RF1LC_1LD0LC_---1RG_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LE_1RD1RE_0LF1RC_1RD0RC_---1LG_0LF1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1372_15 : ~halts (TM_from_str "1RB1RA_1RC1RE_1LD1RG_1RA0LE_1LF0LB_1RC0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LE_1RD1LG_1LA0RE_1RF0RB_1LC0RD_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1372_16 : ~halts (TM_from_str "1RB1RA_1RC1RF_0LD1LC_1RF1LE_---1LB_0RA1LG_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LF_0RD1RC_1LF1RE_---1RB_0LA1RG_1RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1372_17 : ~halts (TM_from_str "1RB1RA_1RC1RF_0LD1RE_1RF1LE_1RG1LD_0LF0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LF_0RD1LE_1LF1RE_1LG1RD_0RF0RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1372_18 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD0RG_1RC0LE_1LD1LF_1RE0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LF_1RD0LG_1LC0RE_1RD1RF_1LE0RD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1372_19 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD1LC_0LB0LE_0RF0LD_1RG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LF_1RD1RC_0RB0RE_0LF0RD_1LG---_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1372_20 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD1LC_1RA1LE_1LF0LD_0LG0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LF_1RD1RC_1LA1RE_1RF0RD_0RG0RE_---0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1372_21 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD1LC_1RA1LE_1LF0LD_1LG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LF_1RD1RC_1LA1RE_1RF0RD_1RG0RE_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1372_22 : ~halts (TM_from_str "1RB1RA_1RC1RF_1RD---_1LE0RA_0LG1LF_1LD0LE_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LF_1LD---_1RE0LA_0RG1RF_1RD0RE_1RA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1372_23 : ~halts (TM_from_str "1RB1RA_1RC1RF_1RD---_1LE0RA_1LG1LF_1LD0LE_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LF_1LD---_1RE0LA_1RG1RF_1RD0RE_1RC1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1372_24 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD---_0RA0RE_0LG0LF_1LG1LE_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD---_0LA0LE_0RG0RF_1RG1RE_1LD1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
