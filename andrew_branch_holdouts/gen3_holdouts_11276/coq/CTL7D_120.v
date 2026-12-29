(* CTL7D_120.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 120) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_00 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1RG1LD_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_01 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1RG1LD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_02 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1RG1LD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_03 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1RG1LD_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_04 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1RG1LD_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_05 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1RG1LD_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_06 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1RG1LD_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_07 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1RG1LD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_08 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1RG1LD_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_09 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1RG1LD_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_10 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1RG1LD_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_11 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1RG1LD_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_12 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1RG1LD_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_13 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_14 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_15 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_16 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_17 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_18 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_19 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_20 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_21 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_22 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_23 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_24 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
