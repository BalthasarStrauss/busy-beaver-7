(* CTL7D_1602.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1602) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1602_00 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA1LD_1RB0LC_1RF0RG_0RB---_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA1RD_1LB0RC_1LF0LG_0LB---_1LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1602_01 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA1LD_1RB0LC_1RF0RG_0RB---_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA1RD_1LB0RC_1LF0LG_0LB---_1LD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1602_02 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA1LD_1RB0LC_1RF0RG_0RB---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA1RD_1LB0RC_1LF0LG_0LB---_1LD0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1602_03 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA1LD_1RB0LC_1RF0RG_0RB---_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA1RD_1LB0RC_1LF0LG_0LB---_1LD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1602_04 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA1LD_1RB0LC_1RF0RG_0RB---_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA1RD_1LB0RC_1LF0LG_0LB---_1LD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1602_05 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RE0LD_0LB0LG_1RF1LF_0RB1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LE0RD_0RB0RG_1LF1RF_0LB1LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1602_06 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RE1LD_1LC0LC_0RG1LF_0RA1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LE1RD_1RC0RC_0LG1RF_0LA1LF_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1602_07 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RF0LD_1LE0LG_0RB1RA_---1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LF0RD_1RE0RG_0LB1LA_---1LD_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1602_08 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RF0LD_1LE0LG_0RB1RA_1LE1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LF0RD_1RE0RG_0LB1LA_1RE1LF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1602_09 : ~halts (TM_from_str "1RB1RE_1LC0LC_0LD0RD_1LE1RD_0RA0LF_1LC0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_0RD0LD_1RE1LD_0LA0RF_1RC0RG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1602_10 : ~halts (TM_from_str "1RB1RE_1LC0LC_0LD0RD_1LE1RD_0RA0LF_1LC0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_0RD0LD_1RE1LD_0LA0RF_1RC0RG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1602_11 : ~halts (TM_from_str "1RB1RE_1LC0LC_0LD1LB_1RE0LE_0RF---_1LB0RG_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_0RD1RB_1LE0RE_0LF---_1RB0LG_0RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1602_12 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1LB_0RA1RE_1LC1RF_1RG1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1RD1RB_0LA1LE_1RC1LF_1LG1LD_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1602_13 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1LB_1LE0RC_1RF0LC_---0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1RD1RB_1RE0LC_1LF0RC_---0LG_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1602_14 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1LB_1RA1RG_1RF0RA_---1RD_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1RD1RB_1LA1LG_1LF0LA_---1LD_1RC0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1602_15 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1RC_1RE0LB_1RF0RA_---1RG_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1RD1LC_1LE0RB_1LF0LA_---1LG_0LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1602_16 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1RC_1RE0LB_1RF1LF_---1RG_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1RD1LC_1LE0RB_1LF1RF_---1LG_0LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1602_17 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RA0LD_1LC0LF_0RC0RG_1LB1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1LA0RD_1RC0RF_0LC0LG_1RB1RD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1602_18 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RA1LD_1LB0LF_---0RF_1RB0RG_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1LA1RD_1RB0RF_---0LF_1LB0LG_0LC1LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1602_19 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RD0LB_0RA0LE_1RG1RF_0LG---_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1LD0RB_0LA0RE_1LG1LF_0RG---_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1602_20 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RD0LB_0RA1RD_1RF---_0RG1RF_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1LD0RB_0LA1LD_1LF---_0LG1LF_0LB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1602_21 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RD0LB_0RG1RE_0LE0RF_1RD1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1LD0RB_0LG1LE_0RE0LF_1LD1LA_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1602_22 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RD1LB_0LC1RE_0RG1RF_0RD1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1LD1RB_0RC1LE_0LG1LF_0LD1RA_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1602_23 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RD1LB_1LC1RE_0RA0RF_0RG1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1LD1RB_1RC1LE_0LA0LF_0LG1LD_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1602_24 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RD1LB_1LG1RE_0RA0RF_0RG1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1LD1RB_1RG1LE_0LA0LF_0LG1LD_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
