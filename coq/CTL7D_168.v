(* CTL7D_168.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 168) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_168_00 : ~halts (TM_from_str "1RB1RF_0RC1RB_1RD0RA_1LE0RG_1LF0LE_1RC0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LB_1LD0LA_1RE0LG_1RF0RE_1LC0RD_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_168_01 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LD0LG_1LE1RB_0RA1LC_---0RE_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LD_1RD0RG_1RE1LB_0LA1RC_---0LE_1RE1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_168_02 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD1RA_1LE1LD_0RF0LE_1LC0RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD1LA_1RE1RD_0LF0RE_1RC0LC_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_168_03 : ~halts (TM_from_str "1RB1RF_1LB0RC_1RF1LD_0LE1RG_1RC0LG_---1RD_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB0LC_1LF1RD_0RE1LG_1LC0RG_---1LD_0LA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_168_04 : ~halts (TM_from_str "1RB1RF_1LC---_0LE0LD_1LC1RB_0RF1RA_1LG1RE_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RE0RD_1RC1LB_0LF1LA_1RG1LE_1RE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_168_05 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LD0LC_0RE0RF_1RA1RD_0LE0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1RD0RC_0LE0LF_1LA1LD_0RE0RG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_168_06 : ~halts (TM_from_str "1RB1RF_1LC0LC_0RA0LD_1LE0LG_1LC0LB_0RA1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_0LA0RD_1RE0RG_1RC0RB_0LA1LF_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_168_07 : ~halts (TM_from_str "1RB1RF_1LC0LC_0RA0LD_1LE0LG_1LC0LB_0RA1RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_0LA0RD_1RE0RG_1RC0RB_0LA1LF_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_168_08 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RG0LD_1RE0LB_1RA---_1RD0RC_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LG0RD_1LE0RB_1LA---_1LD0LC_0LA1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_168_09 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RA0LD_0LE1LB_0LC1RF_0LF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_1LA0RD_0RE1RB_0RC1LF_0RF1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_168_10 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0LF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0RF1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_168_11 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE1LG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_168_12 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_168_13 : ~halts (TM_from_str "1RB1RF_1LC0LE_0RD0LB_0RG1RA_1LB1LB_1RG---_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_0LD0RB_0LG1LA_1RB1RB_1LG---_1LA1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_168_14 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RA1RD_1LE0LD_0RA1LC_0RG1RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1LA1LD_1RE0RD_0LA1RC_0LG1LD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_168_15 : ~halts (TM_from_str "1RB1RF_1LC0LF_1RA0LD_1RE0LB_0LB1RG_1LE0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RF_1LA0RD_1LE0RB_0RB1LG_1RE0LE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_168_16 : ~halts (TM_from_str "1RB1RF_1LC0LF_1RA0LD_1RE0LE_1RB1LD_0LF0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RF_1LA0RD_1LE0RE_1LB1RD_0RF0LG_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_168_17 : ~halts (TM_from_str "1RB1RF_1LC0LG_0LD0RD_1LF1RE_1LF---_0RA0LB_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_0RD0LD_1RF1LE_1RF---_0LA0RB_1LC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_168_18 : ~halts (TM_from_str "1RB1RF_1LC0LG_0LD0RD_1LF1RE_1LF---_0RA0LB_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_0RD0LD_1RF1LE_1RF---_0LA0RB_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_168_19 : ~halts (TM_from_str "1RB1RF_1LC0LG_0LE0RD_---1RC_1LF1RE_0RA0LB_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_0RE0LD_---1LC_1RF1LE_0LA0RB_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_168_20 : ~halts (TM_from_str "1RB1RF_1LC0RA_---0RD_1LA1LE_0LD1RG_0RB1LD_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_---0LD_1RA1RE_0RD1LG_0LB1RD_0RB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_168_21 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LD0LC_0RE1LC_1LA0RG_0LF0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RD0RC_0LE1RC_1RA0LG_0RF0RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_168_22 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LF0LD_1RE0LG_0RC1LC_1RA---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RF0RD_1LE0RG_0LC1RC_1LA---_0RA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_168_23 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LF0LD_1RE0LG_0RC1LC_1RA---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RF0RD_1LE0RG_0LC1RC_1LA---_1RD0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_168_24 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_0LE1LD_1LF1LD_0RG0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RB_0RE1RD_1RF1RD_0LG0RB_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
