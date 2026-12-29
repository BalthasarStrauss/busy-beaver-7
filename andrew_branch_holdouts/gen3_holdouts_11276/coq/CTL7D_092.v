(* CTL7D_092.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 92) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_00 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_1RG1LA_0RB1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_1LG1RA_0LB1RA_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_01 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_1RG1LA_0RB1LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_1LG1RA_0LB1RA_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_02 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_1RG1LA_0RB1LA_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_1LG1RA_0LB1RA_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_03 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_0LG1RA_0RB1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_0RG1LA_0LB1RA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_04 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_0LG1RA_0RB1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_0RG1LA_0LB1RA_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_05 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_0LG1RA_0RB1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_0RG1LA_0LB1RA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_06 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_0LG1RA_0RB1LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_0RG1LA_0LB1RA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_07 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_0LG1RA_0RB1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_0RG1LA_0LB1RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_08 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_0LG1RA_0RB1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_0RG1LA_0LB1RA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_09 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_0LG1RA_0RB1LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_0RG1LA_0LB1RA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_10 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_0LG1RA_0RB1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_0RG1LA_0LB1RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_11 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_0LG1RA_0RB1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_0RG1LA_0LB1RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_12 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_0LG1RA_0RB1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_0RG1LA_0LB1RA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_13 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_0LG1RA_0RB1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_0RG1LA_0LB1RA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_14 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_0LG1RA_0RB1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_0RG1LA_0LB1RA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_15 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_0LG1RA_0RB1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_0RG1LA_0LB1RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_16 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_0LG1RA_0RB1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_0RG1LA_0LB1RA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_17 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_0LG1RA_0RB1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_0RG1LA_0LB1RA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_18 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_0LG1RA_0RB1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_0RG1LA_0LB1RA_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_19 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_0LG1RA_0RB1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_0RG1LA_0LB1RA_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_20 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_0LG1RA_0RB1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_0RG1LA_0LB1RA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_21 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_0LG1RA_0RB1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_0RG1LA_0LB1RA_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_22 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_0LG1RA_0RB1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_0RG1LA_0LB1RA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_23 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_0LG1RA_0RB1LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_0RG1LA_0LB1RA_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_24 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_0RG1RA_0RB1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_0LG1LA_0LB1RA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
