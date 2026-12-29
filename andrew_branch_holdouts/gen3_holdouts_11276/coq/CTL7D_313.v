(* CTL7D_313.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 313) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_00 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0LG0LC_1LA0RB_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_01 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0LG0LC_1LA0RB_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_02 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0LG0LC_1LA0RB_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_03 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0LG0LC_1LA0RB_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_04 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0LG0LC_1LA0RB_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_05 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0LG0LC_1LA0RB_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_06 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0LG0LC_1LA0RB_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_07 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0LG0LC_1LA0RB_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_08 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0LG0LC_1LA0RB_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_09 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0LG0LC_1LA0RB_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_10 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0LG0LC_1LA0RB_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_11 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0LG0LC_1LA0RB_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_12 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0LG0LC_1LA0RB_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_13 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0LG0LC_1LA0RB_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_14 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0LG0LC_1LA0RB_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_15 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0LG0LC_1LA0RB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_16 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0LG0LC_1LA0RB_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_17 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0LG0LC_1LA0RB_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_18 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0LG0LC_1LA0RB_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_19 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0LG0LC_1LA0RB_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_20 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0LG0LC_1LA0RB_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_21 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0LG0LC_1LA0RB_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_22 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1LG0RC_1RA0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1RG0LC_1LA0RB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_23 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1LG0RC_1RA0LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1RG0LC_1LA0RB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_24 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1LG0RC_1RA0LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1RG0LC_1LA0RB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
