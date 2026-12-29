(* CTL7D_6643.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6643) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6643_00 : ~halts (TM_from_str "1RB---_0LC0RG_0RA1RD_1RE0LB_0LF0RG_0RD1LF_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_0LA1LD_1LE0RB_0RF0LG_0LD1RF_1LC1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6643_01 : ~halts (TM_from_str "1RB---_0LC1RG_1LE1LD_0LC1LG_0RF0LB_1LD0RA_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1RE1RD_0RC1RG_0LF0RB_1RD0LA_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6643_02 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LF_0LE1RF_0LB1LE_1RB0RG_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RF_0RE1LF_0RB1RE_1LB0LG_1LA0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6643_03 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LC_0RE0RG_0RG0LF_1LE1LD_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RC_0LE0LG_0LG0RF_1RE1RD_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6643_04 : ~halts (TM_from_str "1RB---_1LC0LB_0RD0LB_0LE1RE_0RF0RA_1RG0RF_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LD0RB_0RE1LE_0LF0LA_1LG0LF_1LD0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6643_05 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LB_1LA0LB_0RF1LC_1RG0RA_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RB_1RA0RB_0LF1RC_1LG0LA_0RE0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6643_06 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LB_0LE0LB_1RE1LC_0RG0LD_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RB_0RE0RB_1LE1RC_0LG0RD_1LD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6643_07 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RF_0RB1LE_0LD1LE_1RG1LB_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD0LF_0LB1RE_0RD1RE_1LG1RB_0LA1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6643_08 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RF_1RE1LD_1RA0LE_0LC1RG_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LF_1LE1RD_1LA0RE_0RC1LG_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6643_09 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RF_0LE1LD_0RA0LB_1RG0RB_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LF_0RE1RD_0LA0RB_1LG0LB_1LE0RG") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6643_10 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LE_1RA0RC_1LF0LG_1RE0LE_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RE_1LA0LC_1RF0RG_1LE0RE_1RF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6643_11 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_1LF1RE_0LF0RD_0RG0LE_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_1RF1LE_0RF0LD_0LG0RE_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6643_12 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RF0LE_1RG1LC_0RG0RA_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LF0RE_1LG1RC_0LG0LA_0RC1RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6643_13 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LF_0RA1LE_0LD0LC_1LC0RA_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0RF_0LA1RE_0RD0RC_1RC0LA_0LF0LG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6643_14 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LF_1LB1LE_1LB0LD_1LE0RA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0RF_1RB1RE_1RB0RD_1RE0LA_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6643_15 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RA_1LE1RE_0LF0RD_1RG0LE_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LA_1RE1LE_0RF0LD_1LG0RE_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6643_16 : ~halts (TM_from_str "1RB0LB_0LC1RD_---1RD_0LE0LA_1LG0RF_1LD0RE_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LD_---1LD_0RE0RA_1RG0LF_1RD0LE_1LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6643_17 : ~halts (TM_from_str "1RB0LB_1LA1LC_1RG0RD_0LB1RE_1RF---_0RG0RA_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1RC_1LG0LD_0RB1LE_1LF---_0LG0LA_0RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6643_18 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD1LD_1LA1RE_1RG0RF_0LA1RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_0LD1RD_1RA1LE_1LG0LF_0RA1LD_---1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6643_19 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_0LC0LA_1RF0RA_1LA---_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LE0RD_0RC0RA_1LF0LA_1RA---_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6643_20 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0RF_1RE---_1RB1RC_0LF0LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0LF_1LE---_1LB1LC_0RF0RG_0RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6643_21 : ~halts (TM_from_str "1RB0LC_1LC---_0RE1LD_0LC1LD_0RF1RE_1RA1RG_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_0LE1RD_0RC1RD_0LF1LE_1LA1LG_1RE0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6643_22 : ~halts (TM_from_str "1RB0LC_1LC0LF_0RD1LB_0RA1RE_1RA1RD_1LG0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RF_0LD1RB_0LA1LE_1LA1LD_1RG0RA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6643_23 : ~halts (TM_from_str "1RB0LD_0LC0RG_0RA1LC_0LE0RG_0RF1RA_1RA---_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LG_0LA1RC_0RE0LG_0LF1LA_1LA---_1LE1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6643_24 : ~halts (TM_from_str "1RB0LD_0RC0RE_1RD0RF_1LA0LC_0LA1RG_1RE0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1LD0LF_1RA0RC_0RA1LG_1LE0RB_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
