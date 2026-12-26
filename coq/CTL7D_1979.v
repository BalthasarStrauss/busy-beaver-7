(* CTL7D_1979.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1979) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1979_00 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD1RD_0LE0RC_0RA0LC_0RE---_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD1LD_0RE0LC_0LA0RC_0LE---_1LE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1979_01 : ~halts (TM_from_str "1RB1RG_0RC1RG_0LD1RD_1LE0LE_1RF0LD_1RA1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LG_0RD1LD_1RE0RE_1LF0RD_1LA1LB_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1979_02 : ~halts (TM_from_str "1RB1RG_0RC1RG_0RD0LF_1RE1RC_1LF0LE_0LA1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LG_0LD0RF_1LE1LC_1RF0RE_0RA1RD_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1979_03 : ~halts (TM_from_str "1RB1RG_0RC1RG_1LD0RE_0LE1LB_1RG0LF_1LC---_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LG_1RD0LE_0RE1RB_1LG0RF_1RC---_0RD0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1979_04 : ~halts (TM_from_str "1RB1RG_0RC1RG_1RD0LD_1RE1RD_1LF---_1LG0LF_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LG_1LD0RD_1LE1LD_1RF---_1RG0RF_0LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1979_05 : ~halts (TM_from_str "1RB1RG_0RC1RG_1RD0LF_0RE0LA_1LF---_1LC0LC_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LG_1LD0RF_0LE0RA_1RF---_1RC0RC_1LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1979_06 : ~halts (TM_from_str "1RB1RG_0RC1RG_1RD0LF_0RE0LA_1LF---_1LC0LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LG_1LD0RF_0LE0RA_1RF---_1RC0RC_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1979_07 : ~halts (TM_from_str "1RB1RG_0RC1RG_1RD0LF_0RE0LB_1LF---_1LC0LC_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LG_1LD0RF_0LE0RB_1RF---_1RC0RC_1LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1979_08 : ~halts (TM_from_str "1RB1RG_0RC1RG_1RD0LF_0RE0LB_1LF---_1LC0LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LG_1LD0RF_0LE0RB_1RF---_1RC0RC_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1979_09 : ~halts (TM_from_str "1RB1RG_0RC1RG_1RD0LF_0RE0LG_1LF---_1LC0LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LG_1LD0RF_0LE0RG_1RF---_1RC0RC_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1979_10 : ~halts (TM_from_str "1RB1RG_0RC1RG_1RD0LF_0RE1RA_1LF---_1LC0LC_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LG_1LD0RF_0LE1LA_1RF---_1RC0RC_1LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1979_11 : ~halts (TM_from_str "1RB1RG_1LB0LC_0LD0LC_1RE0LA_0RF---_0RG1RD_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_0RD0RC_1LE0RA_0LF---_0LG1LD_0LB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1979_12 : ~halts (TM_from_str "1RB1RG_1LB0LC_0RD0RB_0LE1RF_1LC0LB_0RA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_0LD0LB_0RE1LF_1RC0RB_0LA---_0LE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1979_13 : ~halts (TM_from_str "1RB1RG_1LB0LC_1LD0LC_1RE1LA_1RA1LF_---0RA_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_1RD0RC_1LE1RA_1LA1RF_---0LA_0LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1979_14 : ~halts (TM_from_str "1RB1RG_1LB0LC_1LD0RC_0LE0LD_0RF0LC_1RF0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_1RD0LC_0RE0RD_0LF0RC_1LF0LA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1979_15 : ~halts (TM_from_str "1RB1RG_1LB0LC_1LD1LB_1RE1LC_1RF0RE_---0LA_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_1RD1RB_1LE1RC_1LF0LE_---0RA_1LA1RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1979_16 : ~halts (TM_from_str "1RB1RG_1LB0LC_1RD0LA_1RE1LA_1LC0RF_0RE---_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_1LD0RA_1LE1RA_1RC0LF_0LE---_0RD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1979_17 : ~halts (TM_from_str "1RB1RG_1LB0LC_1RD0LF_1RE1LD_0RA0RB_0LC1LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_1LD0RF_1LE1RD_0LA0LB_0RC1RD_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1979_18 : ~halts (TM_from_str "1RB1RG_1LB0LC_1RD0RF_1LE0RA_1LF0LF_1RC0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_1LD0LF_1RE0LA_1RF0RF_1LC0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1979_19 : ~halts (TM_from_str "1RB1RG_1LB0LC_1RD0RF_1LE1RA_1LF0LF_1RC0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_1LD0LF_1RE1LA_1RF0RF_1LC0RE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1979_20 : ~halts (TM_from_str "1RB1RG_1LB0LC_1RD1LF_1RE0LF_---0RF_1RA1LD_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_1LD1RF_1LE0RF_---0LF_1LA1RD_0LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1979_21 : ~halts (TM_from_str "1RB1RG_1LB0RC_0RE0LD_1LC0LF_1LF1RA_1LD1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0LC_0LE0RD_1RC0RF_1RF1LA_1RD1LC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1979_22 : ~halts (TM_from_str "1RB1RG_1LB0RC_1LF1LD_1RE1LC_1RG0LD_1LE0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0LC_1RF1RD_1LE1RC_1LG0RD_1RE0LC_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1979_23 : ~halts (TM_from_str "1RB1RG_1LB0RC_1RE1LD_0LC0RE_1RF0LD_1RA0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0LC_1LE1RD_0RC0LE_1LF0RD_1LA0RB_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1979_24 : ~halts (TM_from_str "1RB1RG_1LB1RC_0LG0RD_1LE1RA_1LF0LF_1RB0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB1LC_0RG0LD_1RE1LA_1RF0RF_1LB0RE_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
