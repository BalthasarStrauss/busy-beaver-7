(* CTL7D_6737.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6737) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6737_00 : ~halts (TM_from_str "1RB0RB_1RC1LE_0RD0RG_0LE0RA_1LB1LF_1RG0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_0LD0LG_0RE0LA_1RB1RF_1LG0RB_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6737_01 : ~halts (TM_from_str "1RB0RB_1RC1LE_1RD0LA_0RE0LE_0LF0RF_1LB0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_1LD0RA_0LE0RE_0RF0LF_1RB0RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6737_02 : ~halts (TM_from_str "1RB0RB_1RC1LF_1RD1RE_1LC0LA_0RA0LF_---1LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RF_1LD1LE_1RC0RA_0LA0RF_---1RG_1RC0RG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6737_03 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LD0LF_---1LE_1LG1LF_0RG1LC_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_0RD0RF_---1RE_1RG1RF_0LG1RC_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6737_04 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LD0LF_0LF1LE_1LG1LF_0RA1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_0RD0RF_0RF1RE_1RG1RF_0LA1RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6737_05 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LD0LF_0LG1LE_1RE1LF_0RA1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_0RD0RF_0RG1RE_1LE1RF_0LA1RC_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6737_06 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD0LG_0RB1LE_1LC0LF_1RF0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_1RD0RG_0LB1RE_1RC0RF_1LF0LB_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6737_07 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD1RC_1LE0LC_---1LF_1RG0LD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_1LD1LC_1RE0RC_---1RF_1LG0RD_1LA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6737_08 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1RA_---0LE_1RA0LF_1LG0LC_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD1LA_---0RE_1LA0RF_1RG0RC_1LG0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6737_09 : ~halts (TM_from_str "1RB0RC_0LC---_0RE1LD_0LC1LD_1RA1RF_0RE1RG_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_0LE1RD_0RC1RD_1LA1LF_0LE1LG_1LC0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6737_10 : ~halts (TM_from_str "1RB0RC_0LC0LG_0LF0LD_0RE0LB_1LF1RE_1LA0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RG_0RF0RD_0LE0RB_1RF1LE_1RA0RA_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6737_11 : ~halts (TM_from_str "1RB0RC_0RC0LG_1RD1RA_1LE---_1LB1LF_0LE1LE_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RG_1LD1LA_1RE---_1RB1RF_0RE1RE_0RA1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6737_12 : ~halts (TM_from_str "1RB0RC_0RC1RB_0RD1RF_0RE0LE_1LE1LA_1RG0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LB_0LD1LF_0LE0RE_1RE1RA_1LG0RF_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6737_13 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RE0LD_1LC0LA_1LD0LF_1RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RE_1LE0RD_1RC0RA_1RD0RF_1LA0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6737_14 : ~halts (TM_from_str "1RB0RC_1LA0RE_1LG1RD_0RB0LE_0LF0RF_0LA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LE_1RG1LD_0LB0RE_0RF0LF_0RA0RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6737_15 : ~halts (TM_from_str "1RB0RC_1LA1RD_1RA1LB_0RG0LE_---1LF_---0LC_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LD_1LA1RB_0LG0RE_---1RF_---0RC_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6737_16 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RD0RB_1LE1RF_0LB0LD_0RA0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LD0LB_1RE1LF_0RB0RD_0LA0LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6737_17 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LD0LB_1LE0LG_1RE1RF_1RA0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_0RD0RB_1RE0RG_1LE1LF_1LA0LA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6737_18 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LA1RD_1LG1LE_---1LB_0RG1LF_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1RA1LD_1RG1RE_---1RB_0LG1RF_1LB0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6737_19 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_1LE1LE_1LB0LF_0RA0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LA0RD_1RE1RE_1RB0RF_0LA0RG_0LD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6737_20 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_1LE1LG_1LB0LF_0RA1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LA0RD_1RE1RG_1RB0RF_0LA1RG_1RB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6737_21 : ~halts (TM_from_str "1RB0RC_1LC1RA_0LG0RD_0RB0LE_1LD1LF_0LD1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_0RG0LD_0LB0RE_1RD1RF_0RD1LA_1LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6737_22 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LG0RD_0RB0LE_1LD1LF_0LD1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1RG0LD_0LB0RE_1RD1RF_0RD1LA_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6737_23 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD0LB_1LA0LB_0RF1LC_1RD0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0RD0RB_1RA0RB_0LF1RC_1LD0LG_1LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6737_24 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0LD_0RA1LE_0LF0LE_0RG1RA_1RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD0RD_0LA1RE_0RF0RE_0LG1LA_1LG1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
