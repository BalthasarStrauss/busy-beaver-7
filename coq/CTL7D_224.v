(* CTL7D_224.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 224) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_224_00 : ~halts (TM_from_str "1RB0LA_0LC1RD_0RE1LA_0RE0RD_1LF0RB_0LG---_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LD_0LE1RA_0LE0LD_1RF0LB_0RG---_1RA1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_224_01 : ~halts (TM_from_str "1RB0LA_0LC1RD_1RG1LA_0RE0RD_1LF0RB_0LG---_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LD_1LG1RA_0LE0LD_1RF0LB_0RG---_1RA1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_224_02 : ~halts (TM_from_str "1RB0LA_0LC1RE_---1RD_1RE1LD_0RF1RA_0RG0RB_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LE_---1LD_1LE1RD_0LF1LA_0LG0LB_1RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_224_03 : ~halts (TM_from_str "1RB0LA_0LC1RE_1RD1LC_1LG0LB_0RF---_0RC0RB_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LE_1LD1RC_1RG0RB_0LF---_0LC0LB_0RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_224_04 : ~halts (TM_from_str "1RB0LA_0LC1RF_0RG0RD_0LE---_1LA1LG_0RG0RF_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LF_0LG0LD_0RE---_1RA1RG_0LG0LF_1RD0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_224_05 : ~halts (TM_from_str "1RB0LA_0LC1RF_1RE0RD_0LE---_1LA1LG_0RG0RF_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LF_1LE0LD_0RE---_1RA1RG_0LG0LF_1RD0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_224_06 : ~halts (TM_from_str "1RB0LA_0LC1RG_1LA1RD_1RE---_0LF1RF_1RC0RG_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LG_1RA1LD_1LE---_0RF1LF_1LC0LG_1RE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_224_07 : ~halts (TM_from_str "1RB0LA_0LC1RG_1RE0RD_1RC0LF_0RF0RA_1LG---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LG_1LE0LD_1LC0RF_0LF0LA_1RG---_1RC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_224_08 : ~halts (TM_from_str "1RB0LA_0RC---_0LD1RE_1LA1LF_1RD0RG_1RE1LC_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_0RD1LE_1RA1RF_1LD0LG_1LE1RC_1LG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_224_09 : ~halts (TM_from_str "1RB0LA_0RC---_0LD1RG_0RE0LF_1LC0RC_1RE1LB_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_0RD1LG_0LE0RF_1RC0LC_1LE1RB_0LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_224_10 : ~halts (TM_from_str "1RB0LA_0RC---_0RD0LE_0RE0LG_1LF1LG_0LE0LC_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_0LD0RE_0LE0RG_1RF1RG_0RE0RC_1LA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_224_11 : ~halts (TM_from_str "1RB0LA_0RC---_0RD1RA_1RE1LB_1LF0LG_0LG1LE_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_0LD1LA_1LE1RB_1RF0RG_0RG1RE_0LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_224_12 : ~halts (TM_from_str "1RB0LA_0RC---_1LD0RC_1RE0LD_1LF1RC_1LB1LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1RD0LC_1LE0RD_1RF1LC_1RB1RG_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_224_13 : ~halts (TM_from_str "1RB0LA_0RC0LA_0LD0RA_1LE1LF_0LA1LD_1LG---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RA_0RD0LA_1RE1RF_0RA1RD_1RG---_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_224_14 : ~halts (TM_from_str "1RB0LA_0RC0LA_0LD0RA_1LE1LF_0LA1LD_1RG---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RA_0RD0LA_1RE1RF_0RA1RD_1LG---_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_224_15 : ~halts (TM_from_str "1RB0LA_0RC0LE_0RD1RA_1LA1RD_1RD1LF_1LB0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RE_0LD1LA_1RA1LD_1LD1RF_1RB0RG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_224_16 : ~halts (TM_from_str "1RB0LA_0RC0LE_0RD1RA_1LA1RD_1RG1LF_1LB0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RE_0LD1LA_1RA1LD_1LG1RF_1RB0RG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_224_17 : ~halts (TM_from_str "1RB0LA_0RC0LE_0RD1RA_1RE1RA_1LB1LF_1RA1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RE_0LD1LA_1LE1LA_1RB1RF_1LA1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_224_18 : ~halts (TM_from_str "1RB0LA_0RC0LF_1RD0LG_1RE1RF_1LA---_1RC1RA_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RF_1LD0RG_1LE1LF_1RA---_1LC1LA_1RC1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_224_19 : ~halts (TM_from_str "1RB0LA_0RC0LF_1RD0RA_1LE---_0LG1LF_1LE1RG_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RF_1LD0LA_1RE---_0RG1RF_1RE1LG_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_224_20 : ~halts (TM_from_str "1RB0LA_0RC0LF_1RD0RA_1LE1RG_0LF1LD_1LA1RF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RF_1LD0LA_1RE1LG_0RF1RD_1RA1LF_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_224_21 : ~halts (TM_from_str "1RB0LA_0RC0LF_1RD0RA_1LE1RG_0LF1LD_1LA1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RF_1LD0LA_1RE1LG_0RF1RD_1RA1LF_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_224_22 : ~halts (TM_from_str "1RB0LA_0RC0LG_1RD0RA_1LE---_0LG1LF_1LE1RG_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RG_1LD0LA_1RE---_0RG1RF_1RE1LG_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_224_23 : ~halts (TM_from_str "1RB0LA_0RC0LG_1RD0RA_1LE1RG_0LF1LD_1LA1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RG_1LD0LA_1RE1LG_0RF1RD_1RA1LF_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_224_24 : ~halts (TM_from_str "1RB0LA_0RC0LG_1RD0RA_1LE1RG_1LF1LD_1LA0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RG_1LD0LA_1RE1LG_1RF1RD_1RA0RA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
