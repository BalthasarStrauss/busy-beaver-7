(* CTL7D_4181.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4181) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4181_00 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD0RF_1LE0LE_0LA0LD_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1RD0LF_1RE0RE_0RA0RD_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4181_01 : ~halts (TM_from_str "1RB1LF_0RC0RF_1LD---_1LE0LE_1RB0LD_1RB1RG_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LF_1RD---_1RE0RE_1LB0RD_1LB1LG_0RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4181_02 : ~halts (TM_from_str "1RB1LF_0RC1LC_1RD1RF_1LE0RG_0LA0LD_1RB0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RC_1LD1LF_1RE0LG_0RA0RD_1LB0LE_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4181_03 : ~halts (TM_from_str "1RB1LF_1LC0LD_1RD1LB_1LG1RE_0RA1RD_0LF0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RD_1LD1RB_1RG1LE_0LA1LD_0RF0RC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4181_04 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RD0LB_1RA0RC_1LG1LB_0RD1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1LD0RB_1LA0LC_1RG1RB_0LD1RF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4181_05 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RD0RC_1LE0LG_1LA0RB_0LD---_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0LD0LC_1RE0RG_1RA0LB_0RD---_0RE0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4181_06 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0RA0RE_1RB0LF_0LG---_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_0LA0LE_1LB0RF_0RG---_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4181_07 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RA0LD_1RE0LE_0RB1LG_0LD1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_1LA0RD_1LE0RE_0LB1RG_0RD1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4181_08 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RE1RD_1RA0RC_1LA1LD_1LE0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1LE1LD_1LA0LC_1RA1RD_1RE0RF_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4181_09 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RG1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LG1LF_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4181_10 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RF0LD_0LE0RD_0LC---_1LG0RB_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1LF0RD_0RE0LD_0RC---_1RG0LB_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4181_11 : ~halts (TM_from_str "1RB1LF_1LC1RF_1LG1LD_1RE0RG_---0RA_1RB1RF_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_1RG1RD_1LE0LG_---0LA_1LB1LF_1LD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4181_12 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LB1RD_1RE0LB_0RA1RF_0RB0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RD_1RB1LD_1LE0RB_0LA1LF_0LB0LG_0LB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4181_13 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0LE_1RE---_1LA0RE_0RG0LF_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD0RE_1LE---_1RA0LE_0LG0RF_0RC1RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4181_14 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0LF_0LE1LB_0LA1LE_---1LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1LD0RF_0RE1RB_0RA1RE_---1RG_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4181_15 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1RC_0LG1LE_1RC1LA_---0LD_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1LC_0RG1RE_1LC1RA_---0RD_1RB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4181_16 : ~halts (TM_from_str "1RB1LF_1RC0RF_0RD---_1LE0LG_1RA0LF_1LD0LB_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LF_0LD---_1RE0RG_1LA0RF_1RD0RB_0LE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4181_17 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LC0LD_1LE0LD_1RA1LB_---0RB_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1RC0RD_1RE0RD_1LA1RB_---0LB_0LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4181_18 : ~halts (TM_from_str "1RB1LG_0LC0LD_---0RD_1LE0LA_1RF1LE_1LA0RE_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RD_---0LD_1RE0RA_1LF1RE_1RA0LE_1RB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4181_19 : ~halts (TM_from_str "1RB1LG_0LC0RC_1RG1RD_1RE1LA_1LF1RB_---1LD_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LC_1LG1LD_1LE1RA_1RF1LB_---1RD_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4181_20 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0LD_1LC0RF_1RD1LA_1LD0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LE_1RA0RD_1RC0LF_1LD1RA_1RD0LA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4181_21 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LD1LC_0RE0LA_---1RF_0RA1RF_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1RD1RC_0LE0RA_---1LF_0LA1LF_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4181_22 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LA1LD_1LC0RE_0RA0LF_1LC0LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_1RA1RD_1RC0LE_0LA0RF_1RC0RB_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4181_23 : ~halts (TM_from_str "1RB1LG_0RC0LC_1LD1RE_1LB---_1RF0RE_1LB0LA_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_1RD1LE_1RB---_1LF0LE_1RB0RA_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4181_24 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD1RA_0LE---_1LA1LF_0LA1LE_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD1LA_0RE---_1RA1RF_0RA1RE_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
