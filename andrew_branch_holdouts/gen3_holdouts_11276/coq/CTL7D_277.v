(* CTL7D_277.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 277) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_00 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RA0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LA0RG_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_01 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RA0LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LA0RG_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_02 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RB0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LB0RG_0RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_03 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RC0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LC0RG_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_04 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RC0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LC0RG_0RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_05 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RC0LG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LC0RG_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_06 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RC0LG_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LC0RG_0LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_07 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RC0LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LC0RG_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_08 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RC0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LC0RG_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_09 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RC0LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LC0RG_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_10 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RD0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LD0RG_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_11 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RD0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LD0RG_0RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_12 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RD0LG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LD0RG_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_13 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RD0LG_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LD0RG_0LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_14 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RD0LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LD0RG_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_15 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RD0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LD0RG_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_16 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RD0LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LD0RG_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_17 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RE0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LE0RG_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_18 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RE0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LE0RG_0RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_19 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RE0LG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LE0RG_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_20 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RE0LG_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LE0RG_0LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_21 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RE0LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LE0RG_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_22 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RE0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LE0RG_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_23 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RE0LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LE0RG_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_277_24 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0RF0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0LF0RG_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
