(* CTL7D_178.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 178) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_00 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LG0LD_1LE1RD_1LA0LF_0RE1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RG0RD_1RE1LD_1RA0RF_0LE1RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_01 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LG0LD_1LE1RD_1LA0LF_0RE1LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RG0RD_1RE1LD_1RA0RF_0LE1RF_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_02 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LG0LD_1LE1RD_1LA0LF_0RE1LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RG0RD_1RE1LD_1RA0RF_0LE1RF_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_03 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LG0LD_1LE1RD_1LA0LF_0RE1LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RG0RD_1RE1LD_1RA0RF_0LE1RF_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_04 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LG0LD_1LE1RD_1LA0LF_0RE1LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RG0RD_1RE1LD_1RA0RF_0LE1RF_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_05 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LG0RD_1RE1LD_1RA0RF_0LE1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_06 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LG0RD_1RE1LD_1RA0RF_0LE1RF_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_07 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LG0RD_1RE1LD_1RA0RF_0LE1RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_08 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LG0RD_1RE1LD_1RA0RF_0LE1RF_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_09 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LG0RD_1RE1LD_1RA0RF_0LE1RF_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_10 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LG0RD_1RE1LD_1RA0RF_0LE1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_11 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LG0RD_1RE1LD_1RA0RF_0LE1RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_12 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LG0RD_1RE1LD_1RA0RF_0LE1RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_13 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LG0RD_1RE1LD_1RA0RF_0LE1RF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_14 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LG0RD_1RE1LD_1RA0RF_0LE1RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_15 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LG0RD_1RE1LD_1RA0RF_0LE1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_16 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LG0RD_1RE1LD_1RA0RF_0LE1RF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_17 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LG0RD_1RE1LD_1RA0RF_0LE1RF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_18 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LG0RD_1RE1LD_1RA0RF_0LE1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_19 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LG0RD_1RE1LD_1RA0RF_0LE1RF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_20 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LG0RD_1RE1LD_1RA0RF_0LE1RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_21 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LG0RD_1RE1LD_1RA0RF_0LE1RF_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_22 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LG0RD_1RE1LD_1RA0RF_0LE1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_23 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LG0RD_1RE1LD_1RA0RF_0LE1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_24 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LG0RD_1RE1LD_1RA0RF_0LE1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
