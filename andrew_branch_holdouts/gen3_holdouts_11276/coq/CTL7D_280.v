(* CTL7D_280.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 280) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_00 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1LG0LG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1RG0RG_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_01 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1LG0LG_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1RG0RG_0LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_02 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1LG0LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1RG0RG_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_03 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1LG0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1RG0RG_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_04 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1LG0LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1RG0RG_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_05 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RA0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LA0RG_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_06 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RA0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LA0RG_0RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_07 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RA0LG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LA0RG_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_08 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RA0LG_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LA0RG_0LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_09 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RA0LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LA0RG_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_10 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RA0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LA0RG_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_11 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RA0LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LA0RG_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_12 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RB0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LB0RG_0RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_13 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RC0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LC0RG_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_14 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RC0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LC0RG_0RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_15 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RC0LG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LC0RG_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_16 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RC0LG_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LC0RG_0LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_17 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RC0LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LC0RG_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_18 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RC0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LC0RG_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_19 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RC0LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LC0RG_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_20 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RD0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LD0RG_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_21 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RD0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LD0RG_0RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_22 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RD0LG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LD0RG_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_23 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RD0LG_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LD0RG_0LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_280_24 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RD0LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LD0RG_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
