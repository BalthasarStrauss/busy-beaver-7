(* CTL7D_4598.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4598) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4598_00 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD1RC_1LE1RA_0RD0LE_---0LG_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_1LD1LC_1RE1LA_0LD0RE_---0RG_0RD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4598_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LA0LF_0RA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA1LC_1RE0RA_1RA0RF_0LA0RG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4598_02 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0LA_1LE0LG_0LF1LC_0RF0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0RA_1RE0RG_0RF1RC_0LF0LB_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4598_03 : ~halts (TM_from_str "1RB1LE_1RC0RE_1RD---_1LA1LD_1RF0LD_1RG1LF_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_1LD---_1RA1RD_1LF0RD_1LG1RF_0RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4598_04 : ~halts (TM_from_str "1RB1LF_1LC0LB_1LE1LD_0LB1LE_1RA1RF_0RG0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RB_1RE1RD_0RB1RE_1LA1LF_0LG0LE_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4598_05 : ~halts (TM_from_str "1RB1LF_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RC_0LE1RD_1LE0RB_1RF0LC_0RA0RG_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4598_06 : ~halts (TM_from_str "1RB1LG_0LC---_1RD1RC_1LE0RC_1LG0LF_0LG0LE_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC---_1LD1LC_1RE0LC_1RG0RF_0RG0RE_0LD1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4598_07 : ~halts (TM_from_str "1RB1LG_0RC1RF_0LD0LE_1LE0RC_0RF0LC_1RA0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_0RD0RE_1RE0LC_0LF0RC_1LA0LE_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4598_08 : ~halts (TM_from_str "1RB1LG_1LC---_1LE0RD_1RC1RD_1LG0LF_0LG0LE_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1RE0LD_1LC1LD_1RG0RF_0RG0RE_0LC1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4598_09 : ~halts (TM_from_str "1RB1RA_0LC1RG_1RA1RD_1LE0RD_1LF1LC_0LE1RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LG_1LA1LD_1RE0LD_1RF1RC_0RE1LD_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4598_10 : ~halts (TM_from_str "1RB1RA_0RC0RB_1LD1RE_0LC1LF_1LC0RE_1LG0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LB_1RD1LE_0RC1RF_1RC0LE_1RG0RF_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4598_11 : ~halts (TM_from_str "1RB1RA_1LC0LD_0RF1LD_0RA1LE_0RA0LB_1RG1RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_0LF1RD_0LA1RE_0LA0RB_1LG1LC_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4598_12 : ~halts (TM_from_str "1RB1RA_1LC0LD_1RF1LD_0RA1LE_0RC0LB_0RG0RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_1LF1RD_0LA1RE_0LC0RB_0LG0LC_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4598_13 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RB1LD_0LE0LC_1RA1LF_1RB0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LE_1LB1RD_0RE0RC_1LA1RF_1LB0RG_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4598_14 : ~halts (TM_from_str "1RB1RD_1LC0RA_---1RA_1LE1RA_1LG1LF_0RA0LE_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_---1LA_1RE1LA_1RG1RF_0LA0RE_1LG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4598_15 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RG1LD_0RA---_1LF0LC_0LF1LB_0RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LG1RD_0LA---_1RF0RC_0RF1RB_0LG0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4598_16 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RG0LD_0RE0LF_1RA0RF_0LA1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LC_1LG0RD_0LE0RF_1LA0LF_0RA1LB_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4598_17 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD1LC_0LE1RG_1RA0LG_---0RE_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD1RC_0RE1LG_1LA0RG_---0LE_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4598_18 : ~halts (TM_from_str "1RB1RF_0RC0RE_0RD---_1RE1RB_1LA1RD_1LG1LF_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LE_0LD---_1LE1LB_1RA1LD_1RG1RF_0LD0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4598_19 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LE0LD_1LC1LE_0RA0LC_1RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1RE0RD_1RC1RE_0LA0RC_1LA0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4598_20 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RB1LD_0RE0LC_0RG1RA_0LD1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1LB1RD_0LE0RC_0LG1LA_0RD1LE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4598_21 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LE0LD_0LC0LE_0RF1LC_1RA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RE0RD_0RC0RE_0LF1RC_1LA1LG_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4598_22 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LE0LD_0LC0RD_0RF1LC_1RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RE0RD_0RC0LD_0LF1RC_1LA0LG_1LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4598_23 : ~halts (TM_from_str "1RB1RF_1LC0RE_---1LD_1RE1LB_1LG1RF_1RA0LG_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_---1RD_1LE1RB_1RG1LF_1LA0RG_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4598_24 : ~halts (TM_from_str "1RB1RF_1LC0RG_---1LD_1RE1LB_0RF1LE_1RA0LE_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_---1RD_1LE1RB_0LF1RE_1LA0RE_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
