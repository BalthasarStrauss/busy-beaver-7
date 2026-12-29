(* CTL7D_061.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 61) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_00 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF1LG_1RF0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0LE_0RA1RD_1LF1RG_1LF0LA_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_01 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF1LG_1RF0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0LE_0RA1RD_1LF1RG_1LF0LA_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_02 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF1LG_1RF0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0LE_0RA1RD_1LF1RG_1LF0LA_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_03 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF1LG_1RF0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0LE_0RA1RD_1LF1RG_1LF0LA_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_04 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF1RG_1RF0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0LE_0RA1RD_1LF1LG_1LF0LA_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_05 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF1RG_1RF0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0LE_0RA1RD_1LF1LG_1LF0LA_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_06 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF1RG_1RF0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0LE_0RA1RD_1LF1LG_1LF0LA_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_07 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF1RG_1RF0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0LE_0RA1RD_1LF1LG_1LF0LA_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_08 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF1RG_1RF0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0LE_0RA1RD_1LF1LG_1LF0LA_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_09 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF1RG_1RF0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0LE_0RA1RD_1LF1LG_1LF0LA_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_10 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF0LG_1RF0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF0RG_1LF0LA_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_11 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF0LG_1RF0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF0RG_1LF0LA_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_12 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF0LG_1RF0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF0RG_1LF0LA_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_13 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF0LG_1RF0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF0RG_1LF0LA_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_14 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF0LG_1RF0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF0RG_1LF0LA_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_15 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF0LG_1RF0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF0RG_1LF0LA_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_16 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF0LG_1RF0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF0RG_1LF0LA_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_17 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF0LG_1RF0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF0RG_1LF0LA_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_18 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF0LG_1RF0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF0RG_1LF0LA_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_19 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF0LG_1RF0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF0RG_1LF0LA_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_20 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF0LG_1RF0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF0RG_1LF0LA_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_21 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF0LG_1RF0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF0RG_1LF0LA_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_22 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF0LG_1RF0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF0RG_1LF0LA_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_23 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF0LG_1RF0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF0RG_1LF0LA_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_24 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF0LG_1RF0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_0RA1RD_1LF0RG_1LF0LA_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
