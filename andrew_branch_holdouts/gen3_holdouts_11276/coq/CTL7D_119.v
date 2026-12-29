(* CTL7D_119.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 119) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_00 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_0RG1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_0LG1LD_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_01 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_0RG1RD_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_0LG1LD_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_02 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_0RG1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_0LG1LD_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_03 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_0RG1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_0LG1LD_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_04 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_0RG1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_0LG1LD_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_05 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_0RG1RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_0LG1LD_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_06 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_0RG1RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_0LG1LD_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_07 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_0RG1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_0LG1LD_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_08 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_0RG1RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_0LG1LD_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_09 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_0RG1RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_0LG1LD_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_10 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_0RG1RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_0LG1LD_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_11 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_0RG1RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_0LG1LD_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_12 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_0RG1RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_0LG1LD_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_13 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_0RG1RD_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_0LG1LD_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_14 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1RG1LD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_15 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1RG1LD_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_16 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1RG1LD_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_17 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1RG1LD_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_18 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1RG1LD_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_19 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1RG1LD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_20 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1RG1LD_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_21 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1RG1LD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_22 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1RG1LD_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_23 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1RG1LD_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_24 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1RG1LD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
