(* CTL7D_4058.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4058) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4058_00 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RD0LB_0RF0RE_0RA1RG_1RG---_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_1LD0RB_0LF0LE_0LA1LG_1LG---_1LE1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4058_01 : ~halts (TM_from_str "1RB1RC_1LC0RA_---1RD_1LF0LE_1RA1LD_1LA1LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_---1LD_1RF0RE_1LA1RD_1RA1RG_1LC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4058_02 : ~halts (TM_from_str "1RB1RC_1LC0RD_1RG0LD_1RA0LE_1LF---_1RC0LF_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LD_1LG0RD_1LA0RE_1RF---_1LC0RF_1RB0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4058_03 : ~halts (TM_from_str "1RB1RC_1LC1LC_1LD0LB_1RE0LC_1RF0RD_1RE0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RC_1RD0RB_1LE0RC_1LF0LD_1LE0LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4058_04 : ~halts (TM_from_str "1RB1RC_1LC1LF_0RG1RD_---1RE_1RF0LA_0LB1LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RF_0LG1LD_---1LE_1LF0RA_0RB1RF_0LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4058_05 : ~halts (TM_from_str "1RB1RC_1LC1RD_1LG1LD_0RB1LE_---0LF_1RD0LD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LD_1RG1RD_0LB1RE_---0RF_1LD0RD_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4058_06 : ~halts (TM_from_str "1RB1RC_1LC1RE_---1LD_1LA0LD_1RF1RF_1RG1LB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_---1RD_1RA0RD_1LF1LF_1LG1RB_0LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4058_07 : ~halts (TM_from_str "1RB1RC_1LC1RE_0LD1LC_1RA1LF_0RG1LF_0LA0RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_0RD1RC_1LA1RF_0LG1RF_0RA0LC_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4058_08 : ~halts (TM_from_str "1RB1RC_1LC1RF_0LD1RD_0RA1LE_1LG1LB_0RB0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_0RD1LD_0LA1RE_1RG1RB_0LB0RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4058_09 : ~halts (TM_from_str "1RB1RC_1RC0LB_1LD0RF_1RA0LE_1RB0LD_1RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_1RD0LF_1LA0RE_1LB0RD_1LA1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4058_10 : ~halts (TM_from_str "1RB1RC_1RC1LE_1RD0RC_1LE0LF_0RA0LB_---1LG_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RE_1LD0LC_1RE0RF_0LA0RB_---1RG_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4058_11 : ~halts (TM_from_str "1RB1RC_1RC1RA_0LD0RF_1LF1LE_1LC0LE_1LG0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LA_0RD0LF_1RF1RE_1RC0RE_1RG0RG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4058_12 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RF_1RA0LE_1RB0LD_1RA1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD0LF_1LA0RE_1LB0RD_1LA1LE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4058_13 : ~halts (TM_from_str "1RB1RD_0LB0RC_1LD1RA_1LE1RB_1LF0LD_1LG0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB0LC_1RD1LA_1RE1LB_1RF0RD_1RG0LC_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4058_14 : ~halts (TM_from_str "1RB1RD_0LC1LB_1LD1LC_0RE0LG_0RF1RE_1RA0LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RB_1RD1RC_0LE0RG_0LF1LE_1LA0RB_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4058_15 : ~halts (TM_from_str "1RB1RD_0LC1LD_---0RD_1LE0RA_1LF1LG_1RD1LE_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RD_---0LD_1RE0LA_1RF1RG_1LD1RE_0RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4058_16 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0LA_1RE0RG_0LF0RF_1RA1LG_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_0LD0RA_1LE0LG_0RF0LF_1LA1RG_0RE1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4058_17 : ~halts (TM_from_str "1RB1RD_0RC0RG_1LD0RA_0LE0LF_1LF1LD_1RA0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1RD0LA_0RE0RF_1RF1RD_1LA0RC_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4058_18 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LA---_1LE1RA_1RG0LF_1RE0LE_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RD_1RA---_1RE1LA_1LG0RF_1LE0RE_0RA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4058_19 : ~halts (TM_from_str "1RB1RD_1LC0LC_0RA0LB_0RE1RF_1LE1LC_---1RG_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_0LA0RB_0LE1LF_1RE1RC_---1LG_1RF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4058_20 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RD1LB_0RF1RE_0RA1RE_---1RG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LD1RB_0LF1LE_0LA1LE_---1LG_1RC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4058_21 : ~halts (TM_from_str "1RB1RD_1LC0LE_1LD0LD_1RE0LC_0RF0RG_1LA0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1RD0RD_1LE0RC_0LF0LG_1RA0RD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4058_22 : ~halts (TM_from_str "1RB1RD_1LC0LF_0LD1LC_0RE0LF_1RA0RG_0LC0RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0RD1RC_0LE0RF_1LA0LG_0RC0LC_---0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4058_23 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RA1LB_0RF0RE_---1LC_1RG0RB_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1LA1RB_0LF0LE_---1RC_1LG0LB_1RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4058_24 : ~halts (TM_from_str "1RB1RD_1LC0RD_1RA1RA_1LE0LG_1RA0LF_1RC0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_1LA1LA_1RE0RG_1LA0RF_1LC0RE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
