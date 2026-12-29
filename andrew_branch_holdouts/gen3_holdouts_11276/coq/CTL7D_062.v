(* CTL7D_062.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 62) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_00 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF0LG_1RF0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF0RG_1LF0LA_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_01 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF0LG_1RF0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF0RG_1LF0LA_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_02 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF0RG_1RF0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF0LG_1LF0LA_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_03 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF0RG_1RF0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF0LG_1LF0LA_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_04 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF0RG_1RF0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF0LG_1LF0LA_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_05 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF0RG_1RF0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF0LG_1LF0LA_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_06 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF0RG_1RF0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF0LG_1LF0LA_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_07 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1LG_1RF0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF1RG_1LF0LA_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_08 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1LG_1RF0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF1RG_1LF0LA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_09 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1LG_1RF0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF1RG_1LF0LA_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_10 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1LG_1RF0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF1RG_1LF0LA_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_11 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1LG_1RF0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF1RG_1LF0LA_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_12 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1LG_1RF0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF1RG_1LF0LA_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_13 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1LG_1RF0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF1RG_1LF0LA_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_14 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1LG_1RF0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF1RG_1LF0LA_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_15 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1LG_1RF0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF1RG_1LF0LA_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_16 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1LG_1RF0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF1RG_1LF0LA_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_17 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1LG_1RF0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF1RG_1LF0LA_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_18 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1RG_1RF0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF1LG_1LF0LA_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_19 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1RG_1RF0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF1LG_1LF0LA_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_20 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1RG_1RF0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF1LG_1LF0LA_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_21 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1RG_1RF0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF1LG_1LF0LA_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_062_22 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1RG_1RF0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF1LG_1LF0LA_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_23 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1LF_0RA0LD_1RD1RA_1LC0RG_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_24 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1LF_0RA0LD_1RD1RA_1LC0RG_---0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
