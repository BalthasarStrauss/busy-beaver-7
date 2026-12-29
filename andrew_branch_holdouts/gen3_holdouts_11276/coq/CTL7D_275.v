(* CTL7D_275.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 275) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_00 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LA0LG_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RA0RG_0LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_01 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LA0LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RA0RG_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_02 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LA0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RA0RG_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_03 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LA0LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RA0RG_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_04 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LB0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RB0RG_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_05 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LB0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RB0RG_0RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_06 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LB0LG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RB0RG_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_07 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LB0LG_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RB0RG_0LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_08 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LB0LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RB0RG_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_09 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LB0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RB0RG_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_10 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LC0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RC0RG_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_11 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LC0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RC0RG_0RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_12 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LC0LG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RC0RG_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_13 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LC0LG_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RC0RG_0LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_14 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LC0LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RC0RG_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_15 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LC0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RC0RG_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_16 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LC0LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RC0RG_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_17 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LD0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RD0RG_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_18 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LD0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RD0RG_0RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_19 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LD0LG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RD0RG_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_20 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LD0LG_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RD0RG_0LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_21 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LD0LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RD0RG_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_22 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LD0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RD0RG_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_23 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LD0LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RD0RG_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_275_24 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LE0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RE0RG_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
