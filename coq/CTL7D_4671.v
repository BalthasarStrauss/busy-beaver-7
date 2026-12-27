(* CTL7D_4671.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4671) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4671_00 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0RB_0RB0LE_1LD0LF_0LG1LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD0LB_0LB0RE_1RD0RF_0RG1RC_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4671_01 : ~halts (TM_from_str "1RB0LD_0LC1RD_---1LD_0RE0LG_0RF1LE_1LF1LA_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LD_---1RD_0LE0RG_0LF1RE_1RF1RA_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4671_02 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_1LE0LG_0RG1LF_1LC---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_1RE0RG_0LG1RF_1RC---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4671_03 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_1LE0LG_1LB0LF_1LD---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_1RE0RG_1RB0RF_1RD---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4671_04 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_1LE0LG_1LB1LF_0LG---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_1RE0RG_1RB1RF_0RG---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4671_05 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_1LE0LG_1RC0LF_0RE---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_1RE0RG_1LC0RF_0LE---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4671_06 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_1LE0LG_1RC0LF_1RE---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_1RE0RG_1LC0RF_1LE---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4671_07 : ~halts (TM_from_str "1RB0LD_0RC1RD_0RD---_0RE0LG_0RF1LE_1LF1LA_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LD_0LD---_0LE0RG_0LF1RE_1RF1RA_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4671_08 : ~halts (TM_from_str "1RB0LD_1LC1RD_---0RB_0RE0LG_0RF1LE_1LF1LA_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_---0LB_0LE0RG_0LF1RE_1RF1RA_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4671_09 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LA_0RF1RG_1RA0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LE_1RA0RA_0LF1LG_1LA0RF_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4671_10 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LD0RG_1LE1LD_1LA0LE_1RB1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_0RD0LG_1RE1RD_1RA0RE_1LB1RF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4671_11 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LD1RG_1LE1LD_1LA0LE_1RB1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_0RD1LG_1RE1RD_1RA0RE_1LB1RA_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4671_12 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD1LE_0LC1LA_0LG1LD_0RB1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD1RE_0RC1RA_0RG1RD_0LB1LB_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4671_13 : ~halts (TM_from_str "1RB0LE_1LC0RG_---1RD_0LB0RE_1LF0LD_1LA1RD_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_---1LD_0RB0LE_1RF0RD_1RA1LD_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4671_14 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LA1LD_0LE---_1LF0RG_0RB1LE_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1RA1RD_0RE---_1RF0LG_0LB1RE_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4671_15 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LA1LD_1LB---_1LG0RF_1RE0LC_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1RA1RD_1RB---_1RG0LF_1LE0RC_0LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4671_16 : ~halts (TM_from_str "1RB0LE_1LC1RE_---1RD_0RB1LD_0RF0LD_0RG1LF_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_---1LD_0LB1RD_0LF0RD_0LG1RF_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4671_17 : ~halts (TM_from_str "1RB0LE_1RC0LE_1LD1RA_1LF1LE_0RA0LD_1RG0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_1RD1LA_1RF1RE_0LA0RD_1LG0LA_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4671_18 : ~halts (TM_from_str "1RB0LE_1RC0LE_1LD1RA_1LF1LE_0RC0LD_1RG0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_1RD1LA_1RF1RE_0LC0RD_1LG0LC_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4671_19 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RG_1LA1LE_0RA1LC_0RE1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LG_1RA1RE_0LA1RC_0LE1LA_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4671_20 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD0RE_1LA0RC_1LB1LF_0LD0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1LD0LE_1RA0LC_1RB1RF_0RD0RG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4671_21 : ~halts (TM_from_str "1RB0LE_1RC1LE_0LD1RF_1RE1LD_0RA0LB_1RA0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_0RD1LF_1LE1RD_0LA0RB_1LA0LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4671_22 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD---_0LE1LD_1RF1LE_0RA0LD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0RD---_0RE1RD_1LF1RE_0LA0RD_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4671_23 : ~halts (TM_from_str "1RB0LF_0LC---_1RE0LD_1LC0LG_1RF0RC_1RD0RC_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_1LE0RD_1RC0RG_1LF0LC_1LD0LC_1RA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4671_24 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LB1RC_1LE0LF_---1LF_0LA1LA_0RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RD_1RB1LC_1RE0RF_---1RF_0RA1RA_0LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
