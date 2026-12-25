(* CTL7D_046.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 46) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_00 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LA1RE_1LE0LA_1RF0RG_1RA0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RD_1RA1LE_1RE0RA_1LF0LG_1LA0LE_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_01 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LA1RE_1LE0LA_1RF0RG_1RA0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RD_1RA1LE_1RE0RA_1LF0LG_1LA0LE_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_02 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LA1RF_0LE0LA_0LB0RC_1RG---_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RD_1RA1LF_0RE0RA_0RB0LC_1LG---_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_03 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LA1RF_1RE0LA_0LB0LE_1RG---_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RD_1RA1LF_1LE0RA_0RB0RE_1LG---_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_046_04 : ~halts (TM_from_str "1RB0LD_0RC1RA_1LD0RA_1LE1LA_1RA1LF_1LG1LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LA_1RD0LA_1RE1RA_1LA1RF_1RG1RC_0RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_05 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_0LE0LE_0RG0LF_1LE0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_0RE0RE_0LG0RF_1RE0RA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_046_06 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA0RF_0RG0LE_1RA1LE_1LE0RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA0LF_0LG0RE_1LA1RE_1RE0LD_0RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_046_07 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA0RF_1RG0LE_1RA1LE_1LE0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA0LF_1LG0RE_1LA1RE_1RE0LD_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_08 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA1RC_0RE0LF_1LF1RG_1LC0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA1LC_0LE0RF_1RF1LG_1RC0LD_---0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_046_09 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD1RE_1LA1LD_0LF1RG_---0LE_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_0RD1LE_1RA1RD_0RF1LG_---0RE_1LB0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_10 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD---_1LE0RF_1LG1LA_1LD1RG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1LD---_1RE0LF_1RG1RA_1RD1LG_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_11 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD0RA_1LE0RG_1LC1LA_---1RC_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1LD0LA_1RE0LG_1RC1RA_---1LC_1RD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_12 : ~halts (TM_from_str "1RB0LD_1LB0RC_0RF1RD_1LE0LF_0LA0LD_1LB0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB0LC_0LF1LD_1RE0RF_0RA0RD_1RB0LG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_13 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RF1RD_1LE0RC_0LA0LD_0LF0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB0LC_1LF1LD_1RE0LC_0RA0RD_0RF0LG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_14 : ~halts (TM_from_str "1RB0LD_1LB1LC_0RD0LA_1LA0RE_1RF1RD_0LF0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1RC_0LD0RA_1RA0LE_1LF1LD_0RF0LG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_15 : ~halts (TM_from_str "1RB0LD_1LB1RC_---1LD_1LF0RE_1RG1RD_0LA0LD_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1LC_---1RD_1RF0LE_1LG1LD_0RA0RD_0RG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_16 : ~halts (TM_from_str "1RB0LD_1LC---_1RA0RD_1LG0RE_1LF1RF_1RC1RE_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1LA0LD_1RG0LE_1RF1LF_1LC1LE_0RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_046_17 : ~halts (TM_from_str "1RB0LD_1LC---_1RA0RD_1LG0RE_1LF1RF_1RC1RF_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1LA0LD_1RG0LE_1RF1LF_1LC1LF_0RA0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_18 : ~halts (TM_from_str "1RB0LD_1LC---_1RE0LD_0LC0RA_0RB1RF_1RG0RC_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1LE0RD_0RC0LA_0LB1LF_1LG0LC_0RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_19 : ~halts (TM_from_str "1RB0LD_1LC---_1RE1LD_0RE0LF_1RG1RC_0LD1LE_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1LE1RD_0LE0RF_1LG1LC_0RD1RE_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_20 : ~halts (TM_from_str "1RB0LD_1LC0LE_1RD1LB_1RA0LB_0RD0RF_1RE0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RE_1LD1RB_1LA0RB_0LD0LF_1LE0LG_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_21 : ~halts (TM_from_str "1RB0LD_1LC0RA_0LG0LD_1LE1LF_1RA0LB_1RF0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_0RG0RD_1RE1RF_1LA0RB_1LF0LE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_22 : ~halts (TM_from_str "1RB0LD_1LC0RC_1RE1LD_0LB0LF_1LA1RF_0LG1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LC_1LE1RD_0RB0RF_1RA1LF_0RG1LE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_23 : ~halts (TM_from_str "1RB0LD_1LC0RD_0LA1LA_0LF0LE_0RF0RG_0RG---_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_0RA1RA_0RF0RE_0LF0LG_0LG---_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_24 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1LC_1LA0LC_1RF1LA_1LG0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RD1RC_1RA0RC_1LF1RA_1RG0LA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
