(* CTL7D_6867.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6867) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6867_00 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LD_0RB1LG_1RF0RC_1LD---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RD_0LB1RG_1LF0LC_1RD---_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6867_01 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LF_0LE1RD_---0RA_1LG0LE_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0RF_0RE1LD_---0LA_1RG0RE_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6867_02 : ~halts (TM_from_str "1RB0LC_1LB0LC_0LD1LG_1RE---_0RE1RF_1LC0LA_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB0RC_0RD1RG_1LE---_0LE1LF_1RC0RA_1LB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6867_03 : ~halts (TM_from_str "1RB0LC_1LB0RC_0RF0LD_0LE0RG_1LA0LE_1LD1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB0LC_0LF0RD_0RE0LG_1RA0RE_1RD1LF_---0LE") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6867_04 : ~halts (TM_from_str "1RB0LC_1LB1LC_1RA1RD_0LE0RF_0RB1RC_---0RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RC_1LA1LD_0RE0LF_0LB1LC_---0LG_0LB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6867_05 : ~halts (TM_from_str "1RB0LC_1LB1LC_1RD0RE_0RF1RA_1LC0LC_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RC_1LD0LE_0LF1LA_1RC0RC_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6867_06 : ~halts (TM_from_str "1RB0LC_1LB1LC_1RD1RF_0RB0LE_0LD1RF_1RA0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RC_1LD1LF_0LB0RE_0RD1LF_1LA0LG_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6867_07 : ~halts (TM_from_str "1RB0LC_1LC---_1RE1LD_1LB0LD_0LA1RF_1LF0RG_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1LE1RD_1RB0RD_0RA1LF_1RF0LG_1RE1LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6867_08 : ~halts (TM_from_str "1RB0LC_1LC0LD_0LA0LD_1RE1LA_0RE0RF_1RG---_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_0RA0RD_1LE1RA_0LE0LF_1LG---_1RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6867_09 : ~halts (TM_from_str "1RB0LC_1LC0LE_0RD0LB_1RG0RA_1LF1LE_1LB---_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RE_0LD0RB_1LG0LA_1RF1RE_1RB---_0RC0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6867_10 : ~halts (TM_from_str "1RB0LC_1LC0LG_0LA0LD_1RE0LB_0RF1LC_0RB0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RG_0RA0RD_1LE0RB_0LF1RC_0LB0LD_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6867_11 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LD0LB_0RE1LG_0LE1RF_1RA0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1RD0RB_0LE1RG_0RE1LF_1LA0LD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6867_12 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LD0LB_0RE1LG_1LA1RF_1RA0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1RD0RB_0LE1RG_1RA1LF_1LA0LD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6867_13 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RD0LD_0LB1LA_1RF0LG_0RB1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LD0RD_0RB1RA_1LF0RG_0LB1LE_1LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6867_14 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RD1LC_0RD1LA_1RG1RF_0LF0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1LD1RC_0LD1RA_1LG1LF_0RF0LA_---1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6867_15 : ~halts (TM_from_str "1RB0LC_1LC1RG_---0LD_1RE0LA_1LF0RF_0RG0LE_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_---0RD_1LE0RA_1RF0LF_0LG0RE_1RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6867_16 : ~halts (TM_from_str "1RB0LC_1RC---_0LD1RE_0RA1LD_0RF1RE_1RG0LE_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_0RD1LE_0LA1RD_0LF1LE_1LG0RE_1LD1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6867_17 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LB0RE_0LA1LB_1RA1RF_1LA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RD_1RB0LE_0RA1RB_1LA1LF_1RA1LG_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6867_18 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD1RB_0LA1LC_---0RF_0RB1RG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_1RD1LB_0RA1RC_---0LF_0LB1LG_0RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6867_19 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD1RB_0LA1LC_0LG0RF_0RB1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_1RD1LB_0RA1RC_0RG0LF_0LB1LE_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6867_20 : ~halts (TM_from_str "1RB0LC_1RC1RE_0RD1LF_1LA1RD_1LF1RB_1LG0LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_0LD1RF_1RA1LD_1RF1LB_1RG0RB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6867_21 : ~halts (TM_from_str "1RB0LC_1RC1RE_0RD1LF_1LA1RD_1LF1RE_1LG0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_0LD1RF_1RA1LD_1RF1LE_1RG0RB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6867_22 : ~halts (TM_from_str "1RB0LC_1RC1RE_0RD1LF_1LA1RD_1LF1RE_1LG0LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_0LD1RF_1RA1LD_1RF1LE_1RG0RB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6867_23 : ~halts (TM_from_str "1RB0LC_1RC1RF_0RD0LG_0RE---_1LA0RE_1RE0RC_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_0LD0RG_0LE---_1RA0LE_1LE0LC_0RB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6867_24 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RA_0LE1LD_0RA0LF_0LG0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1LA_0RE1RD_0LA0RF_0RG0LC_---0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
