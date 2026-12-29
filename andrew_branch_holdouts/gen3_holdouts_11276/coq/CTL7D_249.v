(* CTL7D_249.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 249) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_249_00 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0LF_1RC1RD_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_249_01 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0LF_1RC1RD_---1LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_02 : ~halts (TM_from_str "1RB1LG_1LC1RB_0LE1RD_1LG0RC_1LF---_0RA0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_0RE1LD_1RG0LC_1RF---_0LA0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_03 : ~halts (TM_from_str "1RB1LG_1LC1RB_0LE1RD_1LG0RC_1LF---_1RA0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_0RE1LD_1RG0LC_1RF---_1LA0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_04 : ~halts (TM_from_str "1RB1LG_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RD0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LD0LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_05 : ~halts (TM_from_str "1RB1LG_1LC1RB_0LG0LD_1RA1RE_1RF1LE_1RD0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_0RG0RD_1LA1LE_1LF1RE_1LD0LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_06 : ~halts (TM_from_str "1RB1LG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_0LD0LB_0RE0LF_1RF1LE_0RA0RE_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_07 : ~halts (TM_from_str "1RB1LG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_0LD0LB_0RE0LF_1RF1LE_0RA0RE_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_08 : ~halts (TM_from_str "1RB1LG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_0LD0LB_0RE0LF_1RF1LE_0RA0RE_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_09 : ~halts (TM_from_str "1RB1RA_0RC1RB_0LD1RF_1LE---_0RA0LF_1LG0RC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LB_0RD1LF_1RE---_0LA0RF_1RG0LC_1RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_10 : ~halts (TM_from_str "1RB1RA_0RC1RB_0LD1RF_1LE---_1RA0LF_1LG0RC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LB_0RD1LF_1RE---_1LA0RF_1RG0LC_1RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_249_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_0LG1LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_0RG1RC_0RA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_249_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_0LG1LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_0RG1RC_0RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_249_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_0LG1LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_0RG1RC_0RC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_249_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_0LG1LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_0RG1RC_0RD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_249_15 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_0LG1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_0RG1RC_0RE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_249_16 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_0LG1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_0RG1RC_0RF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_249_17 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_0LG1LC_0LG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_0RG1RC_0RG---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_249_18 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_0LG1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_0RG1RC_0LA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_249_19 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_0LG1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_0RG1RC_0LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_249_20 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_0LG1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_0RG1RC_0LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_249_21 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_0LG1LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_0RG1RC_0LD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_249_22 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_0LG1LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_0RG1RC_0LE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_249_23 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_0LG1LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_0RG1RC_0LF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_249_24 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_0LG1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_0RG1RC_1RA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
