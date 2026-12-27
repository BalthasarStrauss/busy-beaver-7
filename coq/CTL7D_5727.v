(* CTL7D_5727.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5727) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5727_00 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0RF_1RE---_0RF1RE_1LG0LC_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LD_1RA0LF_1LE---_0LF1LE_1RG0RC_1RF0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5727_01 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RF_0LD1RA_1LE1RA_---0RG_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LF_0RD1LA_1RE1LA_---0LG_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5727_02 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA1LB_0RA1RE_1LG0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA1RB_0LA1LE_1RG0RD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5727_03 : ~halts (TM_from_str "1RB1LC_1LA0LA_1LD0LC_0RE0RF_1LA1RF_1RG1RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RA_1RD0RC_0LE0LF_1RA1LF_1LG1LE_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5727_04 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RB1LF_1RB0LE_1RA---_1LG0LA_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0LB1RF_1LB0RE_1LA---_1RG0RA_0RD1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5727_05 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA---_1RE0RE_1RG0LF_0RE1LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RA---_1LE0LE_1LG0RF_0LE1RG_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5727_06 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LF_1RA0RE_1LB1RD_0LC1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RF_1LA0LE_1RB1LD_0RC1RG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5727_07 : ~halts (TM_from_str "1RB1LC_1LC0RC_0LE0RD_1LB1RD_0LA0LF_0LA0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LC_0RE0LD_1RB1LD_0RA0RF_0RA0RG_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5727_08 : ~halts (TM_from_str "1RB1LC_1RC---_1RD1RG_1LE0RC_1RA0LF_1LC1LE_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD1LG_1RE0LC_1LA0RF_1RC1RE_1LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5727_09 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LE1LA_1RE1RG_0RB0LF_0RB1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LD_1RE1RA_1LE1LG_0LB0RF_0LB1RC_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5727_10 : ~halts (TM_from_str "1RB1LD_0LC1RA_0LF1LA_0LE0RB_1LC0RE_1RG0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LA_0RF1RA_0RE0LB_1RC0LE_1LG0RG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5727_11 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RD_0LE1RE_0RG0LF_1LE1RG_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1RD0LD_0RE1LE_0LG0RF_1RE1LG_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5727_12 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD0LA_1LE1LA_1LD0RF_0RD1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD0RA_1RE1RA_1RD0LF_0LD1LF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5727_13 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD0RF_0RB0RD_0LE1RA_0RG---_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RE_1RD0LF_0LB0LD_0RE1LA_0LG---_1RG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5727_14 : ~halts (TM_from_str "1RB1LD_0RC1RA_0RD0RB_0RE0RG_1LF---_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LA_0LD0LB_0LE0LG_1RF---_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5727_15 : ~halts (TM_from_str "1RB1LD_1LC0RC_1LA1RC_0RB1LE_0LF0LA_1LC1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1RA1LC_0LB1RE_0RF0RA_1RC1RG_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5727_16 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LF0RA_1LE0LG_0RB1LA_1LD---_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RF0LA_1RE0RG_0LB1RA_1RD---_0RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5727_17 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1LA_0RC0LC_0LF---_1RG0RG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_0RE1RA_0LC0RC_0RF---_1LG0LG_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5727_18 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RF0LC_1LF0LC_0LA0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1LF0RC_1RF0RC_0RA0LG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5727_19 : ~halts (TM_from_str "1RB1LD_1RC---_1LA1RC_1RG1LE_1LF0LA_0LG1LB_0RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA1LC_1LG1RE_1RF0RA_0RG1RB_0LG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5727_20 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LG_0RC1LE_1LF0LA_0RB---_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RG_0LC1RE_1RF0RA_0LB---_0LG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5727_21 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LF_0RB0LE_0LB1LG_0LC1RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RF_0LB0RE_0RB1RG_0RC1LB_1RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5727_22 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA1RA_0RE0LD_1LF0RE_1LA---_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA1LA_0LE0RD_1RF0LE_1RA---_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5727_23 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RB_---0LE_1LF1LG_0RC1RB_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LB_---0RE_1RF1RG_0LC1LB_1RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5727_24 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RG_0RG0LE_1RA0LF_---0LG_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LG_0LG0RE_1LA0RF_---0RG_0RE1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
