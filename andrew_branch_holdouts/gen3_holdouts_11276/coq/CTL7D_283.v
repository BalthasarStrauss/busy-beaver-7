(* CTL7D_283.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 283) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_00 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0LG0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0RG0RD_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_01 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0LG0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0RG0RD_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_02 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0LG0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0RG0RD_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_03 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0LG0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0RG0RD_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_04 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0LG0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0RG0RD_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_05 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0LG0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0RG0RD_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_06 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0LG0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0RG0RD_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_07 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0LG0LD_1LG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0RG0RD_1RG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_08 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0LG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0RG0RD_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_09 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0LG0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0RG0RD_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_10 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0LG0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0RG0RD_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_11 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0LG0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0RG0RD_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_12 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0LG0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0RG0RD_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_13 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0RG0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0LG0RD_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_14 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0RG0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0LG0RD_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_15 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0RG0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0LG0RD_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_16 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0RG0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0LG0RD_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_17 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0RG0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0LG0RD_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_18 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0RG0LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0LG0RD_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_19 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0RG0LD_0LG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0LG0RD_0RG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_20 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0RG0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0LG0RD_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_21 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0RG0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0LG0RD_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_22 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0RG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0LG0RD_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_23 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0RG0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0LG0RD_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_24 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_0RG0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_0LG0RD_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
