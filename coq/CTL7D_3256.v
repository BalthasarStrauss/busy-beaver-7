(* CTL7D_3256.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3256) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3256_00 : ~halts (TM_from_str "1RB0LA_1RC0LE_0LD1RG_0RB1LB_1RF1LD_0RA---_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RE_0RD1LG_0LB1RB_1LF1RD_0LA---_0LE0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3256_01 : ~halts (TM_from_str "1RB0LA_1RC0LE_1RD0RC_1LB0RF_1LG1LA_1RA1RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RE_1LD0LC_1RB0LF_1RG1RA_1LA1LC_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3256_02 : ~halts (TM_from_str "1RB0LA_1RC0RA_0LD0RC_1LE1LD_0RF0LC_0RG1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_0RD0LC_1RE1RD_0LF0RC_0LG1LF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3256_03 : ~halts (TM_from_str "1RB0LA_1RC1LC_1LD0RG_---0LE_1RF1LE_0RA1LG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RC_1RD0LG_---0RE_1LF1RE_0LA1RG_0LD0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3256_04 : ~halts (TM_from_str "1RB0LB_0LC0LD_---1LD_1LE1LG_0RF1LD_0RG1RF_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RD_---1RD_1RE1RG_0LF1RD_0LG1LF_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3256_05 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD1RD_1LA0LG_0RG1RF_1RB---_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_1RD1LD_1RA0RG_0LG1LF_1LB---_1RB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3256_06 : ~halts (TM_from_str "1RB0LB_0RC0RF_0LD0RB_1LE1LF_1LA0LC_1LG0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LF_0RD0LB_1RE1RF_1RA0RC_1RG0LA_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3256_07 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RB_1LE0LA_1LA0LF_0RE1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LB_1RE0RA_1RA0RF_0LE1RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3256_08 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RB_1RE0LB_1RB1LF_0LD1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LB_1LE0RB_1LB1RF_0RD1RE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3256_09 : ~halts (TM_from_str "1RB0LB_0RC1RA_1RD1RG_1LE0RD_0RB0LF_0LE0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LA_1LD1LG_1RE0LD_0LB0RF_0RE0RA_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3256_10 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LA---_0RE1LA_1RF1RA_1LG0LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LD_1RA---_0LE1RA_1LF1LA_1RG0RG_1RD1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3256_11 : ~halts (TM_from_str "1RB0LB_1LC0RB_1RE0LD_1LA1LG_0RA0RF_1RE1RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LB_1LE0RD_1RA1RG_0LA0LF_1LE1LE_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3256_12 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LF1LA_0LC0RE_1LA0RF_0LA1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RF1RA_0RC0LE_1RA0LF_0RA1RG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3256_13 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RE0LD_1LE0LG_1LA0LE_1RB0RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_0LE0RD_1RE0RG_1RA0RE_1LB0LC_0LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3256_14 : ~halts (TM_from_str "1RB0LB_1LC1LE_1LF1LD_1RA---_1LB0LG_1RG1RE_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_1RF1RD_1LA---_1RB0RG_1LG1LE_1RC0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3256_15 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LD1LD_1RB1LG_0RA1RF_1RB0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0RD1RD_1LB1RG_0LA1LF_1LB0LB_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3256_16 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LE1LD_0LC0RF_1LA0RF_0RG1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RE1RD_0RC0LF_1RA0LF_0LG1LB_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3256_17 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LD0RD_1RA1RE_1LA1LE_0RG0RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1RD0LD_1LA1LE_1RA1RE_0LG0LD_---1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3256_18 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RD1LB_0LA1RE_1RC0RF_---1LG_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LD1RB_0RA1LE_1LC0LF_---1RG_0LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3256_19 : ~halts (TM_from_str "1RB0LB_1RC---_1LD1LE_0LA1LD_0LC0RF_0RD1RG_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC---_1RD1RE_0RA1RD_0RC0LF_0LD1LG_0LF0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3256_20 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0RF_1LE0RB_1LF1LB_1RG1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0LF_1RE0LB_1RF1RB_1LG1LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3256_21 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD0RB_0LA0LE_0LG1LF_0LA0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD0LB_0RA0RE_0RG1RF_0RA0RA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3256_22 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD1RE_1RG1LB_0LB0RF_1LA0RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD1LE_1LG1RB_0RB0LF_1RA0LD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3256_23 : ~halts (TM_from_str "1RB0LC_0LA0LD_1LA1LC_0LE1RE_1RF---_0RG1RB_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0RD_1RA1RC_0RE1LE_1LF---_0LG1LB_0LB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3256_24 : ~halts (TM_from_str "1RB0LC_0LA0LF_1RD0LF_0RE0RG_1LF---_1LC0RB_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0RF_1LD0RF_0LE0LG_1RF---_1RC0LB_1LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
