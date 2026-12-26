(* CTL7D_1916.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1916) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1916_00 : ~halts (TM_from_str "1RB1RF_1RC1LB_0LD0RA_1LE1LD_0RA1LG_0LG1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_0RD0LA_1RE1RD_0LA1RG_0RG1LE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1916_01 : ~halts (TM_from_str "1RB1RF_1RC1LB_0RD0RA_1LE0RG_0LE0LF_1LA0LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_0LD0LA_1RE0LG_0RE0RF_1RA0RB_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1916_02 : ~halts (TM_from_str "1RB1RF_1RC1LB_1LD0RA_1LE1LE_0LA0LD_0RG1RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1RD0LA_1RE1RE_0RA0RD_0LG1LC_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1916_03 : ~halts (TM_from_str "1RB1RF_1RC1LB_1LD0RB_0LG1LE_1LA0RF_---1LD_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1RD0LB_0RG1RE_1RA0LF_---1RD_1RB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1916_04 : ~halts (TM_from_str "1RB1RF_1RC1LB_1LD0RD_1RE0LB_---0RF_0RB1LG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1RD0LD_1LE0RB_---0LF_0LB1RG_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1916_05 : ~halts (TM_from_str "1RB1RF_1RC1LB_1LD0RD_1RE0LB_---0RF_0RB1LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1RD0LD_1LE0RB_---0LF_0LB1RG_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1916_06 : ~halts (TM_from_str "1RB1RF_1RC1LB_1RD0RD_1LE1RA_1LF0RB_0RG0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1LD0LD_1RE1LA_1RF0LB_0LG0RB_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1916_07 : ~halts (TM_from_str "1RB1RF_1RC1LB_1RD0RD_1LE1RA_1LF1RC_0RG0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1LD0LD_1RE1LA_1RF1LC_0LG0RB_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1916_08 : ~halts (TM_from_str "1RB1RF_1RC1LB_1RD1LA_1LD0LE_0RC0LB_---0RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1LD1RA_1RD0RE_0LC0RB_---0LG_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1916_09 : ~halts (TM_from_str "1RB1RF_1RC1LB_1RD1RC_1LE1LG_1LF0LE_0RA0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1LD1LC_1RE1RG_1RF0RE_0LA0RE_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1916_10 : ~halts (TM_from_str "1RB1RF_1RC1LC_1LB0RD_1RG0LE_0LF0RF_0LD1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RC_1RB0LD_1LG0RE_0RF0LF_0RD1RB_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1916_11 : ~halts (TM_from_str "1RB1RF_1RC1LC_1LD0LB_1RA0LE_0LC1RA_0RD0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RC_1RD0RB_1LA0RE_0RC1LA_0LD0LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1916_12 : ~halts (TM_from_str "1RB1RF_1RC1LC_1LD0LC_1RE0LD_0LF---_1LD1RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RC_1RD0RC_1LE0RD_0RF---_1RD1LG_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1916_13 : ~halts (TM_from_str "1RB1RF_1RC1LC_1LD0LC_1RE0LD_0RA0RG_1RE---_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RC_1RD0RC_1LE0RD_0LA0LG_1LE---_0LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1916_14 : ~halts (TM_from_str "1RB1RF_1RC1LC_1LD0LC_1RE0LD_0RA1RG_1LD1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RC_1RD0RC_1LE0RD_0LA1LG_1RD1LE_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1916_15 : ~halts (TM_from_str "1RB1RF_1RC1LC_1LD0LF_0LE0LD_1RE1LC_1RC1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RC_1RD0RF_0RE0RD_1LE1RC_1LC1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1916_16 : ~halts (TM_from_str "1RB1RF_1RC1LC_1RD0LB_1LE0LD_1RA0LC_1RG---_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RC_1LD0RB_1RE0RD_1LA0RC_1LG---_0LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1916_17 : ~halts (TM_from_str "1RB1RF_1RC1LC_1RD0LF_1RE0RG_0RF---_1LG0LB_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RC_1LD0RF_1LE0LG_0LF---_1RG0RB_0RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1916_18 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB1RE_1LB0LB_0RA1RB_1RG0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_0RB1LE_1RB0RB_0LA1LB_1LG0LA_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1916_19 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB1RE_1LB0LB_1LA1RB_1RG0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_0RB1LE_1RB0RB_1RA1LB_1LG0LA_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1916_20 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LD0RB_1RA1LE_1LD0LB_1RG1RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_0RD0LB_1LA1RE_1RD0RB_1LG1LC_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1916_21 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB---_0LE0LD_1LF0LB_0RA1RG_0RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB---_0RE0RD_1RF0RB_0LA1LG_0LE0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1916_22 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB---_0LE0LD_1LF0LB_0RA1RG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB---_0RE0RD_1RF0RB_0LA1LG_1RF0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1916_23 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB---_0LE0LD_1RF0LB_0RA1RG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB---_0RE0RD_1LF0RB_0LA1LG_1RF0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1916_24 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB---_1RA1LE_0RB0LB_1RG0RD_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB---_1LA1RE_0LB0RB_1LG0LD_1LD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
