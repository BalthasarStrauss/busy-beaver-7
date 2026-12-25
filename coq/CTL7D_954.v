(* CTL7D_954.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 954) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_954_00 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1LE_1LG0RE_1RB1RF_1LC0RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1RE_1RG0LE_1LB1LF_1RC0LD_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_954_01 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1RF_1LG0RE_0RC1LE_1LC0RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1LF_1RG0LE_0LC1RE_1RC0LD_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_954_02 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1RF_1LG0RE_0RE1RF_1LC0RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1LF_1RG0LE_0LE1LF_1RC0LD_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_954_03 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1RF_1LG0RE_1RB1RF_1LC0RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1LF_1RG0LE_1LB1LF_1RC0LD_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_954_04 : ~halts (TM_from_str "1RB1LC_1LA1LD_1RB0LA_1LE1RE_1LA1RF_0RG0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1LB0RA_1RE1LE_1RA1LF_0LG0LD_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_954_05 : ~halts (TM_from_str "1RB1LC_1LA1LD_1RD1LB_0LA1RE_1RB0RF_0LD0RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1LD1RB_0RA1LE_1LB0LF_0RD0LG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_954_06 : ~halts (TM_from_str "1RB1LC_1LA1LD_1RD1LF_1RB1RE_1RF0RC_1RG0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1LD1RF_1LB1LE_1LF0LC_1LG0RA_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_954_07 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD0LA_1RE0LD_1RF1RB_1RG0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RF_0RD0RA_1LE0RD_1LF1LB_1LG0LD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_954_08 : ~halts (TM_from_str "1RB1LC_1LA1LF_0RD1LE_1LA1RC_---0RB_0LG1LF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RF_0LD1RE_1RA1LC_---0LB_0RG1RF_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_954_09 : ~halts (TM_from_str "1RB1LC_1LA1LF_1LD1LB_0RE---_0LE1RF_0LA1RG_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RF_1RD1RB_0LE---_0RE1LF_0RA1LG_1LB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_954_10 : ~halts (TM_from_str "1RB1LC_1LA1LG_0LD---_0LE0LG_1RF0RA_1LB0RG_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RG_0RD---_0RE0RG_1LF0LA_1RB0LG_0LF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_954_11 : ~halts (TM_from_str "1RB1LC_1LA1LG_0LD0LB_1RE1LD_0RF1RE_1LB1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RG_0RD0RB_1LE1RD_0LF1LE_1RB1LF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_954_12 : ~halts (TM_from_str "1RB1LC_1LA1LG_0RD1LE_1LA1RC_---0LF_1RC0LC_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RG_0LD1RE_1RA1LC_---0RF_1LC0RC_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_954_13 : ~halts (TM_from_str "1RB1LC_1LA1LG_1RD1LB_---1RE_1RB0RF_0LG1RD_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RG_1LD1RB_---1LE_1LB0LF_0RG1LD_0RA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_954_14 : ~halts (TM_from_str "1RB1LC_1LA1LG_1RD1LF_1RA1RE_0RB0RC_0RA0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RG_1LD1RF_1LA1LE_0LB0LC_0LA0RA_1RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_954_15 : ~halts (TM_from_str "1RB1LC_1LA1RA_0LD1LA_1RE1RG_0RF0RG_---1RE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LA_0RD1RA_1LE1LG_0LF0LG_---1LE_0RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_954_16 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LA_0LE0RA_1RF---_1RE1RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD0RA_0RE0LA_1LF---_1LE1LG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_954_17 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LA_0LE0RA_1RF---_1RF1RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD0RA_0RE0LA_1LF---_1LF1LG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_954_18 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LA_1RE1RB_1RF0RG_---0LG_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD0RA_1LE1LB_1LF0LG_---0RG_0LB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_954_19 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_0LE0RB_1RE1RF_---1RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_0RE0LB_1LE1LF_---1LG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_954_20 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD1LF_0LE---_1RE0RB_1LG0LA_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD1RF_0RE---_1LE0LB_1RG0RA_0RE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_954_21 : ~halts (TM_from_str "1RB1LC_1LA1RC_0RD1LE_1RB1RD_---0LF_1LC1LG_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LC_0LD1RE_1LB1LD_---0RF_1RC1RG_0RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_954_22 : ~halts (TM_from_str "1RB1LC_1LA1RC_1RD1LD_0LF1RE_0RG0LA_1LE0RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LC_1LD1RD_0RF1LE_0LG0RA_1RE0LF_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_954_23 : ~halts (TM_from_str "1RB1LC_1LA1RC_1RD1RG_0RE0LE_0LA0RF_0RB---_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LC_1LD1LG_0LE0RE_0RA0LF_0LB---_0LD1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_954_24 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LF_0RE1RB_0RF0RB_1LG0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_0RB1RF_0LE1LB_0LF0LB_1RG0RD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
