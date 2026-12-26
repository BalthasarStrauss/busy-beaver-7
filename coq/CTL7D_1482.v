(* CTL7D_1482.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1482) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1482_00 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0LB_1LE1LC_1RA0LB_1RG---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0RB_1RE1RC_1LA0RB_1LG---_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1482_01 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0LB_1LE1LC_1RA1RD_1RG---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0RB_1RE1RC_1LA1LD_1LG---_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1482_02 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0LB_1LE1LC_1RC1LB_1RA1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0RB_1RE1RC_1LC1RB_1LA1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1482_03 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0LB_1RE1LC_0LC1RE_1RA0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0RB_1LE1RC_0RC1LE_1LA0LG_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1482_04 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD1LB_1RE1LG_---0LF_0LB1RA_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD1RB_1LE1RG_---0RF_0RB1LA_0RE1RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1482_05 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD1LC_1LE0LC_1RE0RB_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD1RC_1RE0RC_1LE0LB_1LG1RF_---0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1482_06 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD1RA_1LE0LD_0LF1LG_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD1LA_1RE0RD_0RF1RG_1LA0RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1482_07 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LE0LD_1LC0RE_1RA1LC_0RD0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RE0RD_1RC0LE_1LA1RC_0LD0LG_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1482_08 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LF0LD_1RE0LE_0RB1LG_0LD0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RF0RD_1LE0RE_0LB1RG_0RD0RA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1482_09 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LF0LD_1RE0LE_0RB1LG_0LD0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RF0RD_1LE0RE_0LB1RG_0RD0RA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1482_10 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LF1RD_0RB0LE_---0RC_0LG0LA_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RF1LD_0LB0RE_---0LC_0RG0RA_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1482_11 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_0LC0LE_0RB1LD_0LF0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1LA0RD_0RC0RE_0LB1RD_0RF0LG_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1482_12 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_1RC0LE_1LG1LA_0RC0LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1LA0RD_1LC0RE_1RG1RA_0LC0RB_0RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1482_13 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0RD_1LE1RD_0LG0LB_0LE---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1LA0LD_1RE1LD_0RG0RB_0RE---_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1482_14 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LD0LC_0RE1LD_0LF0LB_1RF0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_0RD0RC_0LE1RD_0RF0RB_1LF0LA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1482_15 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LD0LC_0RE1LD_0LF0LB_1RF0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_0RD0RC_0LE1RD_0RF0RB_1LF0LA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1482_16 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RF0LD_1LE0LA_0LB0RB_0RA1LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_0LF0RD_1RE0RA_0RB0LB_0LA1RF_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1482_17 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RF0LD_1LE0LA_0LB0RB_0RA1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_0LF0RD_1RE0RA_0RB0LB_0LA1LC_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1482_18 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LA1LD_1LE0LB_1LF---_1LB0LG_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_1RA1RD_1RE0RB_1RF---_1RB0RG_0RF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1482_19 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LD0LC_1RE0RF_1RC0RB_1RA0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_1RD0RC_1LE0LF_1LC0LB_1LA0RB_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1482_20 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LD1LC_1RE0LF_---0LA_1LG0LE_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_1RD1RC_1LE0RF_---0RA_1RG0RE_1LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1482_21 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LD1RA_1RE1LE_0LF0LD_1RA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_1RD1LA_1LE1RE_0RF0RD_1LA0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1482_22 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RA0RD_1RC0LE_1LD0LF_0LF1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_1LA0LD_1LC0RE_1RD0RF_0RF1RC_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1482_23 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RB0LD_1LE0LB_1LF---_0RG1LD_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_1LB0RD_1RE0RB_1RF---_0LG1RD_1RB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1482_24 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0RC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
