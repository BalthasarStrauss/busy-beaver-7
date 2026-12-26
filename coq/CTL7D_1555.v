(* CTL7D_1555.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1555) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1555_00 : ~halts (TM_from_str "1RB1RD_1LC---_1RD0RA_1LE1RC_1LC1LF_0LG0LE_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LD0LA_1RE1LC_1RC1RF_0RG0RE_0RD1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1555_01 : ~halts (TM_from_str "1RB1RD_1LC---_1RD0RA_1LE1RC_1RF0LE_1LG0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LD0LA_1RE1LC_1LF0RE_1RG0LD_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1555_02 : ~halts (TM_from_str "1RB1RD_1LC---_1RE0LD_0LC0RA_0RB1RF_1RG0RC_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LE0RD_0RC0LA_0LB1LF_1LG0LC_0RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1555_03 : ~halts (TM_from_str "1RB1RD_1LC---_1RF1RA_1LE1RG_0LF0LE_1RC1LD_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LF1LA_1RE1LG_0RF0RE_1LC1RD_0LE0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1555_04 : ~halts (TM_from_str "1RB1RD_1LC---_1RG1LD_1LE0LC_1RF1LC_1LE1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LG1RD_1RE0RC_1LF1RC_1RE1LG_1LA0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1555_05 : ~halts (TM_from_str "1RB1RD_1LC---_1RG1RA_0RE0RA_1RF0LG_1RC1LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LG1LA_0LE0LA_1LF0RG_1LC1RG_1RF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1555_06 : ~halts (TM_from_str "1RB1RD_1LC0LA_---0RD_0RE1RD_1LF1RE_1LG0LB_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RA_---0LD_0LE1LD_1RF1LE_1RG0RB_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1555_07 : ~halts (TM_from_str "1RB1RD_1LC0LB_0LD1LB_0RE0RF_0RA0LG_1RA1RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_0RD1RB_0LE0LF_0LA0RG_1LA1LE_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1555_08 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA0LB_1RE---_0LA0RF_1RG1LC_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA0RB_1LE---_0RA0LF_1LG1RC_0LE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1555_09 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA0LB_1RE---_0LA0RF_1RG1LC_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA0RB_1LE---_0RA0LF_1LG1RC_0LE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1555_10 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA0LB_1RE---_0LA0RF_1RG1RD_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA0RB_1LE---_0RA0LF_1LG1LD_0LE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1555_11 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LA_0RE0RF_1RC0RG_1RE0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RA_0LE0LF_1LC0LG_1LE0LF_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1555_12 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LA_0RE0RF_1RC1RG_1RE0RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RA_0LE0LF_1LC1LG_1LE0LF_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1555_13 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LA_1LE1RC_1RF0LD_1RG0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RA_1RE1LC_1LF0RD_1LG0LE_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1555_14 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RA0LD_1LE0LG_0RB1RF_1RB1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LA0RD_1RE0RG_0LB1LF_1LB1LE_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1555_15 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RA1LA_1RE0LF_0RB1RA_0LB0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LA1RA_1LE0RF_0LB1LA_0RB0RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1555_16 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RA1LA_1RE0LF_0RB1RA_1LE0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LA1RA_1LE0RF_0LB1LA_1RE0RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1555_17 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RA1LB_1RF0RE_---1RB_0RG1RA_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LA1RB_1LF0LE_---1LB_0LG1LA_1LD0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1555_18 : ~halts (TM_from_str "1RB1RD_1LC0LC_---1RA_1LE0RG_1RC1LF_1RA0LD_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_---1LA_1RE0LG_1LC1RF_1LA0RD_1RD1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1555_19 : ~halts (TM_from_str "1RB1RD_1LC0LC_0LD1LB_0RE0RA_1LF0RF_1LG---_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_0RD1RB_0LE0LA_1RF0LF_1RG---_0LA0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1555_20 : ~halts (TM_from_str "1RB1RD_1LC0LC_0RA0LB_0RE---_0RG1LF_1LE1RC_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_0LA0RB_0LE---_0LG1RF_1RE1LC_1LF0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1555_21 : ~halts (TM_from_str "1RB1RD_1LC0LC_0RA0LB_0RE1RF_1LE1LC_---1RG_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_0LA0RB_0LE1LF_1RE1RC_---1LG_1LD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1555_22 : ~halts (TM_from_str "1RB1RD_1LC0LC_1LD1LB_1RE0RG_0LA1RF_1RA0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1RD1RB_1LE0LG_0RA1LF_1LA0LE_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1555_23 : ~halts (TM_from_str "1RB1RD_1LC0LC_1LD1LB_1RE0RG_1LC1RF_1RA0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1RD1RB_1LE0LG_1RC1LF_1LA0LE_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1555_24 : ~halts (TM_from_str "1RB1RD_1LC0LC_1LE0RD_1RA1RC_---0LF_1LG0LD_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1RE0LD_1LA1LC_---0RF_1RG0RD_0RD0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
