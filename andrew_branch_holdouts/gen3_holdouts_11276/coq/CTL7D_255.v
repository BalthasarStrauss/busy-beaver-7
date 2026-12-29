(* CTL7D_255.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 255) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_00 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1LG0LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1RG0RB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_255_01 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1LG0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1RG0RB_---0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_02 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1LG0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1RG0RB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_03 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1LG0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1RG0RB_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_04 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1LG0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1RG0RB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_05 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1LG0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1RG0RB_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_06 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1LG0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1RG0RB_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_07 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1LG0LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1RG0RB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_08 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1LG0LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1RG0RB_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_09 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1LG0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1RG0RB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_10 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1LG0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1RG0RB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_11 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1LG0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1RG0RB_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_12 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1LG0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1RG0RB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_13 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1LG0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1RG0RB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_14 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1LG0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1RG0RB_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_15 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1LG0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1RG0RB_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_16 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1LG0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1RG0RB_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_17 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1LG0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1RG0RB_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_18 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1RG0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1LG0RB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_19 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1RG0LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1LG0RB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_20 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1RG0LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1LG0RB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_21 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1RG0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1LG0RB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_22 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1RG0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1LG0RB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_255_23 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1RG0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1LG0RB_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_255_24 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA1LB_0LE1RD_1RB1LF_1RG0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA1RB_0RE1LD_1LB1RF_1LG0RB_---0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
