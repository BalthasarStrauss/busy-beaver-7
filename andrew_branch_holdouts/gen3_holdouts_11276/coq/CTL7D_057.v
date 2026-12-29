(* CTL7D_057.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 57) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_00 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LE_1RA0RD_0LD0LF_0LE1RG_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_01 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LE_1RA0RD_0LD0LF_0LE1RG_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_02 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LE_1RA0RD_0LD0LF_0LE1RG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_03 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LE_1RA0RD_0LD0LF_0LE1RG_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_04 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LE_1RA0RD_0LD0LF_0LE1RG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_057_05 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LE_1RA0RD_0LD0LF_0LE1RG_0LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_057_06 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LE_1RA0RD_0LD0LF_0LE1RG_0LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_07 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LE_1RA0RD_0LD0LF_0LE1RG_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_08 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LE_1RA0RD_0LD0LF_0LE1RG_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_09 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LE_1RA0RD_0LD0LF_0LE1RG_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_057_10 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LE_1RA0RD_0LD0LF_0LE1RG_1RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_11 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LE_1RA0RD_0LD0LF_0LE1RG_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_12 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LE_1RA0RD_0LD0LF_0LE1RG_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_13 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LE_1RA0RD_0LD0LF_0LE1RG_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_14 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LE_1RA0RD_0LD0LF_0LE1RG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_057_15 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LE_1RA0RD_0LD0LF_0LE1RG_1LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_16 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LE_1RA0RD_0LD0LF_0LE1RG_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_057_17 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LE_1RA0RD_0LD0LF_0LE1RG_1LE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_057_18 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LE_1RA0RD_0LD0LF_0LE1LG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_057_19 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LE_1RA0RD_0LD0LF_0LE1LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_057_20 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LE_1RA0RD_0LD0LF_0LE1LG_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_057_21 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LE_1RA0RD_0LD0LF_0LE1LG_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_22 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LD_0RD0RF_0RE0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LE_1RA0RD_0LD0LF_0LE0RG_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_23 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LD_0RD0RF_0RE0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LE_1RA0RD_0LD0LF_0LE0RG_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_057_24 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LD_0RD0RF_0RE0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LE_1RA0RD_0LD0LF_0LE0RG_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
