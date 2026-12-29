(* CTL7D_191.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 191) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_00 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1LG0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1RG0LA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_01 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1LG0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1RG0LA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_02 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1LG0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1RG0LA_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_03 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1LG0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1RG0LA_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_04 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1LG0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1RG0LA_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_05 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1LG0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1RG0LA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_06 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1LG0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1RG0LA_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_07 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1LG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1RG0LA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_08 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1LG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1RG0LA_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_09 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1LG0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1RG0LA_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_10 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1LG0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1RG0LA_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_11 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1LG0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1RG0LA_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_12 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1LG0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1RG0LA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_13 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1LG0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1RG0LA_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_14 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1LG0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1RG0LA_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_15 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1LG0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1RG0LA_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_16 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1LG0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1RG0LA_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_17 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1LG0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1RG0LA_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_18 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1LG0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1RG0LA_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_19 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1LG0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1RG0LA_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_20 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1LG0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1RG0LA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_21 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1LG0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1RG0LA_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_22 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1LG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1RG0LA_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_23 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1RG0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1LG0LA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_191_24 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_1RG0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_1LG0LA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
