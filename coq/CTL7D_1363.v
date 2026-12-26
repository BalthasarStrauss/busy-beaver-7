(* CTL7D_1363.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1363) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1363_00 : ~halts (TM_from_str "1RB1RA_1LC1RE_0LG0LD_1LA0LF_1LE0RA_0LA1LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0RG0RD_1RA0RF_1RE0LA_0RA1RC_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1363_01 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RA0LD_1RE1LF_1RB1RG_0LE0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0LA0RD_1LE1RF_1LB1LG_0RE0RC_0LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1363_02 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RA1LD_1LC1LE_1LF0LD_1LG0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0LA1RD_1RC1RE_1RF0RD_1RG0LA_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1363_03 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RG1LD_1RE1LC_---1RF_1RC0LF_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0LG1RD_1LE1RC_---1LF_1LC0RF_0RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1363_04 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LA0LD_0RE1LC_1RC1RF_0RG---_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1RA0RD_0LE1RC_1LC1LF_0LG---_0RE1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1363_05 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LA0LD_1LE1LG_1LF0RF_0RB0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1RA0RD_1RE1RG_1RF0LF_0LB0RF_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1363_06 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LD0LC_1LE1LD_0RF1LG_0RA1RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1RD0RC_1RE1RD_0LF1RG_0LA1LF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1363_07 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LD0LC_1RA0LB_0RF---_1RD0LG_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1RD0RC_1LA0RB_0LF---_1LD0RG_1RF1LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1363_08 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LD1LB_1RA0LF_1LF0RD_1RE0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1RD1RB_1LA0RF_1RF0LD_1LE0RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1363_09 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LD1LB_1RA1LF_1LD0RD_0LG0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1RD1RB_1LA1RF_1RD0LD_0RG0RE_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1363_10 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RA0LD_0LE0LC_1RF0LG_0RA---_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LA0RD_0RE0RC_1LF0RG_0LA---_0LF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1363_11 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RA0LD_0LE0LC_1RF0LG_0RA---_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LA0RD_0RE0RC_1LF0RG_0LA---_0LF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1363_12 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RA0LD_1LB1LG_0LF1LE_---0RC_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LA0RD_1RB1RG_0RF1RE_---0LC_0RC0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1363_13 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RB0LD_1RA0LC_0RF0RG_1RA1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LB0RD_1LA0RC_0LF0LG_1LA1LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1363_14 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RB0LD_1RA0LC_0RF1RG_1RA1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LB0RD_1LA0RC_0LF1LG_1LA1LB_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1363_15 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RB0LD_1RC0LC_0LE1RF_0RG---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LB0RD_1LC0RC_0RE1LF_0LG---_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1363_16 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RB0LD_1RC0LC_0RF0RG_1RA1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LB0RD_1LC0RC_0LF0LG_1LA1LB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1363_17 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RB0LD_1RC0LC_0RF1RG_1RA1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LB0RD_1LC0RC_0LF1LG_1LA1LB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1363_18 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RD0LD_1LA0LC_0LE0RF_1RG---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LD0RD_1RA0RC_0RE0LF_1LG---_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1363_19 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RD0LD_1LA0LC_0LE0RF_1RG---_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LD0RD_1RA0RC_0RE0LF_1LG---_1RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1363_20 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RD0LD_1LA0LC_0LE0RF_1RG---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LD0RD_1RA0RC_0RE0LF_1LG---_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1363_21 : ~halts (TM_from_str "1RB1RA_1LC1RF_---0LD_0LE1LD_1LF1LE_0RA0RG_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_---0RD_0RE1RD_1RF1RE_0LA0LG_1LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1363_22 : ~halts (TM_from_str "1RB1RA_1LC1RF_---0RD_0RB1LE_1LD0LG_0RE1LA_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_---0LD_0LB1RE_1RD0RG_0LE1RA_0RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1363_23 : ~halts (TM_from_str "1RB1RA_1LC1RF_0LD0LC_1LE0RG_1RF0LG_1RA0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_0RD0RC_1RE0LG_1LF0RG_1LA0LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1363_24 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LF0LD_0RE0LG_1LA---_0RF1RB_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1RF0RD_0LE0RG_1RA---_0LF1LB_1RE1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
