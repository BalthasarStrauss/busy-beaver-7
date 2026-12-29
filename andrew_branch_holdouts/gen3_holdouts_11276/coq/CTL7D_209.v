(* CTL7D_209.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 209) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_209_00 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0LG_0LA0LB_1RC0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0RG_0RA0RB_1LC0LE_0LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_01 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0LG_0LA0LB_1RC0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0RG_0RA0RB_1LC0LE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_02 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0LG_0LA0LB_1RC0RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0RG_0RA0RB_1LC0LE_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_03 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0LG_0LA0LB_1RC0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0RG_0RA0RB_1LC0LE_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_04 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0LG_0LA0LB_1RC0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0RG_0RA0RB_1LC0LE_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_05 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0LG_0LA0LB_1RC0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0RG_0RA0RB_1LC0LE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_06 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0LG_0LA0LB_1RC0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0RG_0RA0RB_1LC0LE_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_07 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0LG_0LA0LB_1RC0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0RG_0RA0RB_1LC0LE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_08 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0LG_0LA0LB_1RC0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0RG_0RA0RB_1LC0LE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_09 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0LG_0LA0LB_1RC0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0RG_0RA0RB_1LC0LE_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_10 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0LG_0LA0LB_1RC0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0RG_0RA0RB_1LC0LE_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_11 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0LG_0LA0LB_1RC0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0RG_0RA0RB_1LC0LE_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_12 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0LG_0LA0LB_1RC0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0RG_0RA0RB_1LC0LE_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_13 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0LG_0LA0LB_1RC0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0RG_0RA0RB_1LC0LE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_14 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0LG_0LA0LB_1RC0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0RG_0RA0RB_1LC0LE_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_15 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0LG_0LA0LB_1RC0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0RG_0RA0RB_1LC0LE_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_16 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0RG_0LA0LB_1RC0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0LG_0RA0RB_1LC0LE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_17 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0RG_0LA0LB_1RC0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0LG_0RA0RB_1LC0LE_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_18 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0RG_0LA0LB_1RC0RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0LG_0RA0RB_1LC0LE_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_19 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0RG_0LA0LB_1RC0RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0LG_0RA0RB_1LC0LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_20 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0RG_0LA0LB_1RC0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0LG_0RA0RB_1LC0LE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_21 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0RG_0LA0LB_1RC0RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0LG_0RA0RB_1LC0LE_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_209_22 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0RG_0LA0LB_1RC0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0LG_0RA0RB_1LC0LE_---0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_23 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0RG_0LA0LB_1RC0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0LG_0RA0RB_1LC0LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_209_24 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0RG_0LA0LB_1RC0RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0LG_0RA0RB_1LC0LE_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
