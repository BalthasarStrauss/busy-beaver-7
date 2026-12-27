(* CTL7D_4416.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4416) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4416_00 : ~halts (TM_from_str "1RB---_0LC1RD_0LD1LD_1RE0LG_1RG0RF_1RD1RA_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_0RD1RD_1LE0RG_1LG0LF_1LD1LA_1RD1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4416_01 : ~halts (TM_from_str "1RB---_0RC0LA_1RD0LG_1LE1RF_0LE1LC_0RF0RD_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1LD0RG_1RE1LF_0RE1RC_0LF0LD_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4416_02 : ~halts (TM_from_str "1RB---_1LC0LE_0LC1LD_1LE0LD_1LA1RF_0RG0RB_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RC1RD_1RE0RD_1RA1LF_0LG0LB_0LF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4416_03 : ~halts (TM_from_str "1RB---_1LC0LG_1LA1LD_1LE1RF_0RD0LC_0RB0RF_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RA1RD_1RE1LF_0LD0RC_0LB0LF_1RG1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4416_04 : ~halts (TM_from_str "1RB---_1LC0RE_1LF0LD_1LA---_0RE0RC_0LF1LG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RF0RD_1RA---_0LE0LC_0RF1RG_1RD0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4416_05 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LB_1LA0RF_1LG0LD_0RE0LC_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RB_1RA0LF_1RG0RD_0LE0RC_0RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4416_06 : ~halts (TM_from_str "1RB---_1RC1RD_0LB0RD_1LE1RC_0RC0LF_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_0RB0LD_1RE1LC_0LC0RF_0RF1RG_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4416_07 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LB_0LD0LE_1RD1LF_0LA0LF_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RB_0RD0RE_1LD1RF_0RA0RF_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4416_08 : ~halts (TM_from_str "1RB0LA_0LC---_1RD1LB_0RD0RE_1LF0LB_0LF1LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC---_1LD1RB_0LD0LE_1RF0RB_0RF1RG_1RB0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4416_09 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LD0RD_1LA1LE_0LF1LA_1RG---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0RD0LD_1RA1RE_0RF1RA_1LG---_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4416_10 : ~halts (TM_from_str "1RB0LA_1LC0LG_0RE0LD_1RC---_0RE1RF_1LG0LB_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0LE0RD_1LC---_0LE1LF_1RG0RB_1LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4416_11 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RF0LD_1RE---_0RE0RB_0LC1LG_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LF0RD_1LE---_0LE0LB_0RC1RG_0LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4416_12 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RE0LD_1LA---_0RE0RF_1LG0RB_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1LE0RD_1RA---_0LE0LF_1RG0LB_0RG1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4416_13 : ~halts (TM_from_str "1RB0LA_1LC1RE_0LF1LD_1RB---_1LE0RB_1LA0RG_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_0RF1RD_1LB---_1RE0LB_1RA0LG_0RG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4416_14 : ~halts (TM_from_str "1RB0LA_1RC1LA_1RD0LD_1RE1LA_1LB0RF_0RF0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RA_1LD0RD_1LE1RA_1RB0LF_0LF0LG_1LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4416_15 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD0LC_1LA---_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LE_1RD0RC_1RA---_0LE0LF_1RG0RD_0RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4416_16 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LA0LD_1LA1LD_0RF1RG_---1RB_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RA0RD_1RA1RD_0LF1LG_---1LB_1RC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4416_17 : ~halts (TM_from_str "1RB0LC_0LA1RE_0LD1LC_0RE1LG_1LA0RF_1RG1LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LE_0RD1RC_0LE1RG_1RA0LF_1LG1RA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4416_18 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD0LG_---0LE_1LA1RF_1RE0RA_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_1RD0RG_---0RE_1RA1LF_1LE0LA_1LF1RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4416_19 : ~halts (TM_from_str "1RB0LD_0LB1LC_1RA1LF_1LD0LE_0LF1LE_1RG---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1RC_1LA1RF_1RD0RE_0RF1RE_1LG---_0LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4416_20 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA---_1LF0LC_0RE0RD_0LF1LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA---_1RF0RC_0LE0LD_0RF1RG_1RC0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4416_21 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RF_0LE1LD_0RC1LB_0RG1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LF_0RE1RD_0LC1RB_0LG1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4416_22 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD0RF_0LA1LE_1LD---_1LA0LG_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD0LF_0RA1RE_1RD---_1RA0RG_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4416_23 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RE_1LA0RC_0LD0LF_0RC0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0LE_1RA0LC_0RD0RF_0LC0RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4416_24 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LG1LD_1LE0LD_0RF---_1RF0LC_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RG1RD_1RE0RD_0LF---_1LF0RC_0LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
