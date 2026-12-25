(* CTL7D_189.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 189) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_189_00 : ~halts (TM_from_str "1RB---_1LB1RC_0RB0LD_1LA0LE_0RD1LF_1RG0LF_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0LB0RD_1RA0RE_0LD1RF_1LG0RF_0LC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_189_01 : ~halts (TM_from_str "1RB---_1LB1RC_0RC0RD_1LE1LA_0LE1LF_0LA0LG_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0LC0LD_1RE1RA_0RE1RF_0RA0RG_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_189_02 : ~halts (TM_from_str "1RB---_1LB1RC_1RD0RB_1RE0LG_1RF0RD_1LG0RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LD0LB_1LE0RG_1LF0LD_1RG0LA_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_189_03 : ~halts (TM_from_str "1RB---_1LC---_1RD0LC_1LE0RF_0LF0LE_1LC1RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC---_1LD0RC_1RE0LF_0RF0RE_1RC1LG_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_189_04 : ~halts (TM_from_str "1RB---_1LC---_1RE0LD_0LC0RA_0RB1RF_1RG0RC_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC---_1LE0RD_0RC0LA_0LB1LF_1LG0LC_0RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_189_05 : ~halts (TM_from_str "1RB---_1LC0LA_0RD1RC_1RE0LF_0RB0LC_1LD1LG_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_0LD1LC_1LE0RF_0LB0RC_1RD1RG_1RB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_189_06 : ~halts (TM_from_str "1RB---_1LC0LA_0RD1RC_1RE0LF_0RB0RD_1LD1LG_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_0LD1LC_1LE0RF_0LB0LD_1RD1RG_1RB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_189_07 : ~halts (TM_from_str "1RB---_1LC0LA_1LF0LD_1LE0RF_1RC1LB_1RD1RG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_1RF0RD_1RE0LF_1LC1RB_1LD1LG_0LC0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_189_08 : ~halts (TM_from_str "1RB---_1LC0LB_0LD0RD_0RE1LB_1RF1RA_0LD1RG_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RD0LD_0LE1RB_1LF1LA_0RD1LG_1LD1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_189_09 : ~halts (TM_from_str "1RB---_1LC0LB_0LD1LB_1RD0RE_1LF1RF_0LD1RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RD1RB_1LD0LE_1RF1LF_0RD1LG_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_189_10 : ~halts (TM_from_str "1RB---_1LC0LB_0LD1LC_1RD1LE_0RG1RF_1RA0RE_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RD1RC_1LD1RE_0LG1LF_1LA0LE_0RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_189_11 : ~halts (TM_from_str "1RB---_1LC0LB_0LG1LD_1RE1LD_0RF1RE_1LC0RE_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RG1RD_1LE1RD_0LF1LE_1RC0LE_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_189_12 : ~halts (TM_from_str "1RB---_1LC0LB_0LG1RD_1RA1RE_1LF0RC_0LG1LF_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RG1LD_1LA1LE_1RF0LC_0RG1RF_0RD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_189_13 : ~halts (TM_from_str "1RB---_1LC0LB_0LG1RD_1RE1LD_0RF1RE_1LC0RE_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RG1LD_1LE1RD_0LF1LE_1RC0LE_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_189_14 : ~halts (TM_from_str "1RB---_1LC0LB_0RD0LC_1LB1RE_1RF1LF_1RG1LA_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LD0RC_1RB1LE_1LF1RF_1LG1RA_1LE0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_189_15 : ~halts (TM_from_str "1RB---_1LC0LB_0RD0LD_1LB0RE_1RG1RF_0RE0RA_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LD0RD_1RB0LE_1LG1LF_0LE0LA_0RF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_189_16 : ~halts (TM_from_str "1RB---_1LC0LB_0RE1LD_1LA1LG_0RA1RF_1RC1RF_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LE1RD_1RA1RG_0LA1LF_1LC1LF_0LE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_189_17 : ~halts (TM_from_str "1RB---_1LC0LB_0RE1LD_1LA1LG_0RA1RF_1RC1RF_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LE1RD_1RA1RG_0LA1LF_1LC1LF_0LF0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_189_18 : ~halts (TM_from_str "1RB---_1LC0LB_1LC0LD_1LE1LC_0RF0LB_1RA0LG_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1RC0RD_1RE1RC_0LF0RB_1LA0RG_1LG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_189_19 : ~halts (TM_from_str "1RB---_1LC0LB_1LD0LB_0LE0RF_1RD1RF_0RG1RG_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1RD0RB_0RE0LF_1LD1LF_0LG1LG_0RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_189_20 : ~halts (TM_from_str "1RB---_1LC0LB_1LD0LB_0LE0RF_1RF1RF_0RG1RG_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1RD0RB_0RE0LF_1LF1LF_0LG1LG_0RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_189_21 : ~halts (TM_from_str "1RB---_1LC0LB_1LD0LD_1RE0LF_0LB0RF_1LA0RG_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1RD0RD_1LE0RF_0RB0LF_1RA0LG_1RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_189_22 : ~halts (TM_from_str "1RB---_1LC0LB_1LD0LD_1RE0LF_0LE0RF_1LA0RG_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1RD0RD_1LE0RF_0RE0LF_1RA0LG_1RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_189_23 : ~halts (TM_from_str "1RB---_1LC0LB_1LE1LD_1LB1RE_0RF0LB_1RG0RD_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1RE1RD_1RB1LE_0LF0RB_1LG0LD_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_189_24 : ~halts (TM_from_str "1RB---_1LC0LB_1LF0RD_1RC1RE_1RC0RB_1LA0LG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1RF0LD_1LC1LE_1LC0LB_1RA0RG_1RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
