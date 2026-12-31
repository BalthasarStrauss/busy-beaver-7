(* CTL7D_6987.v — 18 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6987) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6987_00 : ~halts (TM_from_str "1RB1RD_1LC0LC_0RF1RA_1LE0RB_1LD1LA_0RG---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_0LF1LA_1RE0LB_1RD1RA_0LG---_0LE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6987_01 : ~halts (TM_from_str "1RB1RD_1LC1RB_---0RA_1LA1RE_1LF1LC_1LG1LF_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_---0LA_1RA1LE_1RF1RC_1RG1RF_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6987_02 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0LG0RE_0RF1LE_---0RG_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0RG0LE_0LF1RE_---0LG_0LC0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6987_03 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0RC0LE_0LD1RF_1LE0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0LC0RE_0RD1LF_1RE0LG_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6987_04 : ~halts (TM_from_str "1RB1RD_1RC1RE_0RD---_0RE0RG_1LF1RA_1LE1LA_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_0LD---_0LE0LG_1RF1LA_1RE1RA_0RG0RE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6987_05 : ~halts (TM_from_str "1RB1RE_0RC0LD_0RD1RG_1RE0LF_0LF1RC_0LA1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_0LD1LG_1LE0RF_0RF1LC_0RA1RE_1RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6987_06 : ~halts (TM_from_str "1RB1RE_0RC0RG_0RD1RD_1LD1LE_0RC0LF_1RA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0LD1LD_1RD1RE_0LC0RF_1LA0RE_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6987_07 : ~halts (TM_from_str "1RB1RE_0RC1RB_0RD0LF_1LD1LA_1LG1LC_0LG0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LB_0LD0RF_1RD1RA_1RG1RC_0RG0RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6987_08 : ~halts (TM_from_str "1RB1RE_1LC0LB_0RA1RD_1LF1LB_0RC---_1RF0RG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_0LA1LD_1RF1RB_0LC---_1LF0LG_1LC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6987_09 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RE0LD_1LC1LE_1LD0RA_1RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1LE0RD_1RC1RE_1RD0LA_1LG---_0LA1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6987_10 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RF0LD_1RE0LC_0RD---_0RB1LG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LF0RD_1LE0RC_0LD---_0LB1RG_1LA1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6987_11 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LE1LD_0LC0RE_0RA1LB_1RG0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1RE1RD_0RC0LE_0LA1RB_1LG0LA_---1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6987_12 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RE0LD_1LB0LG_1LB0RA_0RD0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LE0RD_1RB0RG_1RB0LA_0LD0LE_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6987_13 : ~halts (TM_from_str "1RB1RF_1LC1RC_---0RD_1RA1LE_1RD1LF_0LG0RE_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LC_---0LD_1LA1RE_1LD1RF_0RG0LE_1LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6987_14 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RE0LD_1LC1LD_0RG1RF_0RA1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1LE0RD_1RC1RD_0LG1LF_0LA1LB_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6987_15 : ~halts (TM_from_str "1RB1RG_0RC0RD_1RD0LC_1RE0LA_1LF0RA_0LA0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1LD0RC_1LE0RA_1RF0LA_0RA0RE_1RF---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6987_16 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LD0LC_0LE0RE_1RF0RA_1RD0RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1RD0RC_0RE0LE_1LF0LA_1LD0LC_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6987_17 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD0LB_0LE1LC_0RA0RF_0LF1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD0RB_0RE1RC_0LA0LF_0RF1RD_0LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
