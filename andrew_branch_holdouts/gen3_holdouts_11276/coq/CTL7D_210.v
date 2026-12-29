(* CTL7D_210.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 210) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_210_00 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0RG_0LA0LB_1RC0RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0LG_0RA0RB_1LC0LE_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_210_01 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0RG_0LA0LB_1RC0RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0LG_0RA0RB_1LC0LE_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_210_02 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0RG_0LA0LB_1RC0RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0LG_0RA0RB_1LC0LE_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_210_03 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0RG_0LA0LB_1RC0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0LG_0RA0RB_1LC0LE_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_210_04 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0RG_0LA0LB_1RC0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0LG_0RA0RB_1LC0LE_---1RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_210_05 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0RG_0LA0LB_1RC0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0LG_0RA0RB_1LC0LE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_210_06 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0RG_0LA0LB_1RC0RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0LG_0RA0RB_1LC0LE_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_210_07 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0RG_0LA0LB_1RC0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0LG_0RA0RB_1LC0LE_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_210_08 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0RG_0LA0LB_1RC0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0LG_0RA0RB_1LC0LE_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_210_09 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0RG_0LA0LB_1RC0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0LG_0RA0RB_1LC0LE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_210_10 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0RG_0LA0LB_1RC0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0LG_0RA0RB_1LC0LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_210_11 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0RG_0LA0LB_1RC0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0LG_0RA0RB_1LC0LE_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_210_12 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0RG_0LA0LB_1RC0RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0LG_0RA0RB_1LC0LE_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_210_13 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0RG_0LA0LB_1RC0RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0LG_0RA0RB_1LC0LE_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_210_14 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0RG_0LA0LB_1RC0RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE0LG_0RA0RB_1LC0LE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_210_15 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE1LG_0LA0LB_1RC0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE1RG_0RA0RB_1LC0LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_210_16 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE1LG_0LA0LB_1RC0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE1RG_0RA0RB_1LC0LE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_210_17 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE1LG_0LA0LB_1RC0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE1RG_0RA0RB_1LC0LE_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_210_18 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE1LG_0LA0LB_1RC0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE1RG_0RA0RB_1LC0LE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_210_19 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE1LG_0LA0LB_1RC0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE1RG_0RA0RB_1LC0LE_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_210_20 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE1LG_0LA0LB_1RC0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE1RG_0RA0RB_1LC0LE_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_210_21 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE1LG_0LA0LB_1RC0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE1RG_0RA0RB_1LC0LE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_210_22 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE1LG_0LA0LB_1RC0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE1RG_0RA0RB_1LC0LE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_210_23 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE1LG_0LA0LB_1RC0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE1RG_0RA0RB_1LC0LE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_210_24 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE1LG_0LA0LB_1RC0RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LA_1RE1RG_0RA0RB_1LC0LE_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
