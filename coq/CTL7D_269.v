(* CTL7D_269.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 269) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_00 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LA0RD_1RE0LF_---0RC_0LG0RB_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RD_1RA0LD_1LE0RF_---0LC_0RG0LB_1LG1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_01 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LB0RE_0LG1LE_0LA1RF_0RA0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RD_1RB0LE_0RG1RE_0RA1LF_0LA0LC_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_02 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LB1LE_1RG0LC_1LB1RF_1RG0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RD_1RB1RE_1LG0RC_1RB1LF_1LG0LA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_03 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LD0RG_0LE0LD_1LF0LB_0RC0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RD_1RD0LG_0RE0RD_1RF0RB_0LC0LA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_269_04 : ~halts (TM_from_str "1RB0LC_1RC0LD_1RD1RG_1LE0RD_1RA0LF_1LB1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RD_1LD1LG_1RE0LD_1LA0RF_1RB1RB_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_269_05 : ~halts (TM_from_str "1RB0LC_1RC0LD_1RD1RG_1LE1RG_1RA0LF_1LB1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RD_1LD1LG_1RE1LG_1LA0RF_1RB1RB_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_06 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LD1RA_0LD1LB_1RD1RF_0RG---_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RD1LA_0RD1RB_1LD1LF_0LG---_0LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_07 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LD1RC_0LE0LD_0LF1LB_1RF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RD1LC_0RE0RD_0RF1RB_1LF1LG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_08 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LD1RG_---0RB_1LF1LC_1RC1LE_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RD1LG_---0LB_1RF1RC_1LC1RE_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_09 : ~halts (TM_from_str "1RB0LC_1RC0LF_1RD1RA_0LE1RG_1RB1LE_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RF_1LD1LA_0RE1LG_1LB1RE_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_10 : ~halts (TM_from_str "1RB0LC_1RC0LG_1RD1RF_1LE0RB_0LA0LA_1LG---_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RG_1LD1LF_1RE0LB_0RA0RA_1RG---_0RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_11 : ~halts (TM_from_str "1RB0LC_1RC0RA_0RD1LD_0LE0RG_1LA0LF_1LE---_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_0LD1RD_0RE0LG_1RA0RF_1RE---_1RG0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_12 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA0LD_1LE0RC_0LA0LF_0LG1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA0RD_1RE0LC_0RA0RF_0RG1RC_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_13 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA1LD_0RE1LE_1LF1RE_---0LG_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA1RD_0LE1RE_1RF1LE_---0RG_0RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_14 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA1LD_1LE0LB_1LB1LF_1LG---_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA1RD_1RE0RB_1RB1RF_1RG---_1LA1RD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_15 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA1RD_0LE0RG_0LF0LE_1RF0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA1LD_0RE0LG_0RF0RE_1LF0LA_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_269_16 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA1RD_0LE0RG_0LF0LE_1RF0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA1LD_0RE0LG_0RF0RE_1LF0LA_---1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_17 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA1RD_0LE1RG_0LF0LE_1RF0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA1LD_0RE1LG_0RF0RE_1LF0LA_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_18 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA1RD_0LE1RG_0LF0LE_1RF0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA1LD_0RE1LG_0RF0RE_1LF0LA_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_19 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA1RD_1LD1RE_---0LF_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA1LD_1RD1LE_---0RF_0RG0RF_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_20 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA1RD_1LE0RE_---1RF_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA1LD_1RE0LE_---1LF_0RG0RF_1LG0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_21 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA1RD_1LE1RE_---1RF_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA1LD_1RE1LE_---1LF_0RG0RF_1LG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_269_22 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA1RD_1RE0LB_---1LF_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA1LD_1LE0RB_---1RF_0RG0RF_1LG0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_269_23 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA1RD_1RE0RE_---1LF_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA1LD_1LE0LE_---1RF_0RG0RF_1LG0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_24 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD---_0LE1LD_0LF1LG_1RF0RD_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD---_0RE1RD_0RF1RG_1LF0LD_0RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
