(* CTL7D_239.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 239) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_239_00 : ~halts (TM_from_str "1RB0LB_0LC1RD_1LA1LB_1RA0RE_1RC1RF_0RG0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LD_1RA1RB_1LA0LE_1LC1LF_0LG0RA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_239_01 : ~halts (TM_from_str "1RB0LB_0LC1RE_1LA1LD_1LC0LF_1RA0RB_0LG0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_1RA1RD_1RC0RF_1LA0LB_0RG0RC_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_239_02 : ~halts (TM_from_str "1RB0LB_0LC1RG_---1LD_1RE1LF_1RD1RA_0LA1LF_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LG_---1RD_1LE1RF_1LD1LA_0RA1RF_0LD0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_239_03 : ~halts (TM_from_str "1RB0LB_0RC0LA_0LD0RD_1LE1RE_1RG0RF_---1LC_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_0RD0LD_1RE1LE_1LG0LF_---1RC_0LD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_239_04 : ~halts (TM_from_str "1RB0LB_0RC0LA_0LD0RD_1LE1RF_0LA0LD_1RG---_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_0RD0LD_1RE1LF_0RA0RD_1LG---_0LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_239_05 : ~halts (TM_from_str "1RB0LB_0RC0LA_0LD0RD_1LE1RF_0LA0LD_1RG---_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_0RD0LD_1RE1LF_0RA0RD_1LG---_0LD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_239_06 : ~halts (TM_from_str "1RB0LB_0RC0LA_0LD0RD_1LE1RG_1RF0LD_0RD1LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_0RD0LD_1RE1LG_1LF0RD_0LD1RB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_239_07 : ~halts (TM_from_str "1RB0LB_0RC0LC_1LD1RE_1LA0RB_1RD1RF_---0RG_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RC_1RD1LE_1RA0LB_1LD1LF_---0LG_1LB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_239_08 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LC1LD_1RE0LG_---0RF_1RA1RF_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RD_1RC1RD_1LE0RG_---0LF_1LA1LF_1LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_239_09 : ~halts (TM_from_str "1RB0LB_0RC0LE_1LD---_1LA0LC_1RD0RF_0RG0RD_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RE_1RD---_1RA0RC_1LD0LF_0LG0LD_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_239_10 : ~halts (TM_from_str "1RB0LB_0RC0LE_1LD0RG_1LA0LD_1RA0RF_1LE1RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RE_1RD0LG_1RA0RD_1LA0LF_1RE1LC_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_239_11 : ~halts (TM_from_str "1RB0LB_0RC0LE_1LD1RC_0LE0RF_0RG0LF_1LE0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RE_1RD1LC_0RE0LF_0LG0RF_1RE0RA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_239_12 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD0LA_1LE0RB_1LF0LD_0RC0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RE_1LD0RA_1RE0LB_1RF0RD_0LC0RG_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_239_13 : ~halts (TM_from_str "1RB0LB_0RC0LF_1RD0RG_0RE1RA_1LA1LE_0LE1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RF_1LD0LG_0LE1LA_1RA1RE_0RE1RB_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_239_14 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD0RF_1LE0RD_0LA0LC_1LF0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD0LF_1RE0LD_0RA0RC_1RF0LA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_239_15 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD0RF_1LE1LD_0LA0LC_1LF0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD0LF_1RE1RD_0RA0RC_1RF0LA_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_239_16 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD---_1LE0RF_0RC1LF_0LE1RA_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1LD---_1RE0LF_0LC1RF_0RE1LA_0RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_239_17 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD0RG_1LE---_1RF1RE_1LB0LA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1LD0LG_1RE---_1LF1LE_1RB0RA_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_239_18 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD0RG_1RE---_1RF1RE_1LB0LA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1LD0LG_1LE---_1LF1LE_1RB0RA_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_239_19 : ~halts (TM_from_str "1RB0LB_0RC0RC_1LD1RC_0LE0RF_0RG0LF_1LE0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LC_1RD1LC_0RE0LF_0LG0RF_1RE0RA_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_239_20 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LC1LA_0LG0LE_0LF1LE_---1LD_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_1RC1RA_0RG0RE_0RF1RE_---1RD_0LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_239_21 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LC1LA_0LG0LE_0LF1LE_---1LD_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_1RC1RA_0RG0RE_0RF1RE_---1RD_0LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_239_22 : ~halts (TM_from_str "1RB0LB_0RC0RF_0LD0RB_1LE1LG_1LA0LC_0LC0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LF_0RD0LB_1RE1RG_1RA0RC_0RC0LA_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_239_23 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LB1RD_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LG_1RB1LD_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_239_24 : ~halts (TM_from_str "1RB0LB_0RC0RG_1RD---_1LE0LG_0LA1LF_0LE1LA_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LG_1LD---_1RE0RG_0RA1RF_0RE1RA_1RD0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
