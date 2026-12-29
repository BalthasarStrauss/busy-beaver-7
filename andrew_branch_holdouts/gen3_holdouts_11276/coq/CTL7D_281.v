(* CTL7D_281.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 281) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_00 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RD0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LD0RG_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_01 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RD0LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LD0RG_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_02 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RE0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LE0RG_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_03 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RE0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LE0RG_0RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_04 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RE0LG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LE0RG_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_05 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RE0LG_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LE0RG_0LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_06 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RE0LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LE0RG_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_07 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RE0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LE0RG_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_08 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RE0LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LE0RG_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_09 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RF0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LF0RG_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_10 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RF0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LF0RG_0RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_11 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RF0LG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LF0RG_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_12 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RF0LG_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LF0RG_0LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_13 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RF0LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LF0RG_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_14 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RF0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LF0RG_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_15 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RF0LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LF0RG_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_16 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RG0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LG0RG_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_17 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RG0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LG0RG_0RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_18 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RG0LG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LG0RG_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_19 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RG0LG_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LG0RG_0LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_20 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RG0LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LG0RG_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_21 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RG0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LG0RG_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_22 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1RG0LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_1LG0RG_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_23 : ~halts (TM_from_str "1RB1RD_1RC0LA_0LA1RC_1RE1LD_1LF0RC_---0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_0RA1LC_1LE1RD_1RF0LC_---0RG_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_281_24 : ~halts (TM_from_str "1RB1RD_1RC0LA_0LA1RC_1RE1LD_1LF0RC_---0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_0RA1LC_1LE1RD_1RF0LC_---0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
