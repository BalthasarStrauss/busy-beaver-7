(* CTL7D_208.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 208) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_00 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA1RD_1LD0RF_0RE1LG_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_01 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA1RD_1LD0RF_0RE1LG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_02 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA1RD_1LD0RF_0RE1LG_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_03 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA1RD_1LD0RF_0RE1LG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_04 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA1RD_1LD0RF_0RE1LG_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_05 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA1RD_1LD0RF_0RE1LG_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_06 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA1RD_1LD0RF_0RE1LG_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_07 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA1RD_1LD0RF_0RE1LG_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_08 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA1RD_1LD0RF_0RE1LG_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_09 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA1RD_1LD0RF_0RE1LG_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_208_10 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA1RD_1LD0RF_0RE1LG_1RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_11 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA1RD_1LD0RF_0RE1LG_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_12 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA1RD_1LD0RF_0RE1LG_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_13 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA1RD_1LD0RF_0RE1LG_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_14 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA1RD_1LD0RF_0RE1LG_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_15 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA1RD_1LD0RF_0RE1LG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_16 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA1RD_1LD0RF_0RE1LG_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_17 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA1RD_1LD0RF_0RE1LG_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_18 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA1RD_1LD0RF_0RE1LG_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_19 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0LG_0LA0LB_1RC0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0RG_0RA0RB_1LC0LE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_20 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0LG_0LA0LB_1RC0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0RG_0RA0RB_1LC0LE_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_21 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0LG_0LA0LB_1RC0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0RG_0RA0RB_1LC0LE_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_22 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0LG_0LA0LB_1RC0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0RG_0RA0RB_1LC0LE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_23 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0LG_0LA0LB_1RC0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0RG_0RA0RB_1LC0LE_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_208_24 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0LG_0LA0LB_1RC0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0RG_0RA0RB_1LC0LE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
