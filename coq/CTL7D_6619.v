(* CTL7D_6619.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6619) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6619_00 : ~halts (TM_from_str "1RB---_0LC0LB_0RA1RD_1RE0LE_0LF0RG_0RB1LF_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_0LA1LD_1LE0RE_0RF0LG_0LB1RF_1LC1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6619_01 : ~halts (TM_from_str "1RB---_0LC0LD_0RD1LA_0RF0RE_1LF0RG_1LG1RE_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_0LD1RA_0LF0LE_1RF0LG_1RG1LE_1LD0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6619_02 : ~halts (TM_from_str "1RB---_0LC1RB_1LE0RD_1RC0RE_1RD1LF_1LG1LA_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LB_1RE0LD_1LC0LE_1LD1RF_1RG1RA_0RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6619_03 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LB_0RE0LB_1LB0RA_0RB0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RB_0LE0RB_1RB0LA_0LB0LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6619_04 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LC_1LE0RF_0RG0LF_0RC0LB_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RC_1RE0LF_0LG0RF_0LC0RB_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6619_05 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LC_0RE0RG_1LF0LE_0RG0LE_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RC_0LE0LG_1RF0RE_0LG0RE_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6619_06 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1RD_0RG1LE_1LF0LB_1RC0RE_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1LD_0LG1RE_1RF0RB_1LC0LE_1LE0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6619_07 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LB_1LA1LF_1LF0RG_0LC1RE_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RB_1RA1RF_1RF0LG_0RC1LE_1LC0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6619_08 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_1RF0RB_0LD1LC_0RA1RG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RE0LD_1LF0LB_0RD1RC_0LA1LG_1LC0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6619_09 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LB_1RD0RE_0RA0RF_1LA1LG_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RB_1LD0LE_0LA0LF_1RA1RG_0RC0LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6619_10 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RF_1LE1LD_1RC0LD_1RG1LB_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0RD0LF_1RE1RD_1LC0RD_1LG1RB_0LA1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6619_11 : ~halts (TM_from_str "1RB---_1RC0LD_0LD0RE_1LB1LD_1RG1LF_1RC0LC_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0RD0LE_1RB1RD_1LG1RF_1LC0RC_0LA1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6619_12 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RB_1RE0RG_0LE1LF_1RE0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD0LB_1LE0LG_0RE1RF_1LE0RG_1LA0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6619_13 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RF_1LG0LE_1LG1LF_0LB1RB_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD0LF_1RG0RE_1RG1RF_0RB1LB_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6619_14 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RA_1LF1RE_0LG0RD_0LG1LF_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LA_1RF1LE_0RG0LD_0RG1RF_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6619_15 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_1LE1RE_0LF0RD_1RB0LE_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_1RE1LE_0RF0LD_1LB0RE_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6619_16 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RD_1RF1LB_0LB1RD_0RA0RG_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LD_1LF1RB_0RB1LD_0LA0LG_0RA1LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6619_17 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RG_1RF0LE_1LA1LC_1LA1RC_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LG_1LF0RE_1RA1RC_1RA1LC_0RB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6619_18 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0LE_0RA1LC_0LD0RC_0RG0RF_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD0RE_0LA1RC_0RD0LC_0LG0LF_1RE0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6619_19 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0LE_0RA1LC_0LD0RC_0RG1RG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD0RE_0LA1RC_0RD0LC_0LG1LG_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6619_20 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0LE_1LF1LC_0LD0RC_0RG1RG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD0RE_1RF1RC_0RD0LC_0LG1LG_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6619_21 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD0RA_1RE---_1LE1LF_0LG1LB_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RF_1RD0LA_1LE---_1RE1RF_0RG1RB_1RC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6619_22 : ~halts (TM_from_str "1RB0LA_0RC0RD_0LD1RE_1LA0RG_1RF---_1RD1LB_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_0RD1LE_1RA0LG_1LF---_1LD1RB_1LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6619_23 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LF1LD_1RE---_0RE1RB_0RG1LA_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LB_0RF1RD_1LE---_0LE1LB_0LG1RA_0RG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6619_24 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RE0LD_0LC1LE_1RA1RA_1RG---_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0LE0RD_0RC1RE_1LA1LA_1LG---_0LB0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
