(* CTL7D_1832.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1832) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1832_00 : ~halts (TM_from_str "1RB1LE_1LC0RE_0RA0LD_1LC1LF_1RC1RG_0RE1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_0LA0RD_1RC1RF_1LC1LG_0LE1RE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1832_01 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA1LD_0RB1LG_0LF1LE_1RD0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA1RD_0LB1RG_0RF1RE_1LD0RD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1832_02 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RD1RC_1RE0RE_0LA1LA_---0RG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0LD1LC_1LE0LE_0RA1RA_---0LG_1RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1832_03 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RG1LD_1RA0LF_---1RB_1RC0LD_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0LG1RD_1LA0RF_---1LB_1LC0RD_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1832_04 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RA1LD_1RE1LG_1RD0LF_---1LE_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1LA1RD_1LE1RG_1LD0RF_---1RE_0LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1832_05 : ~halts (TM_from_str "1RB1LE_1LC1LF_---1LD_0RE1LB_1RA0RB_1RG0LF_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RF_---1RD_0LE1RB_1LA0LB_1LG0RF_0LE1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1832_06 : ~halts (TM_from_str "1RB1LE_1LC1LF_1RD0LB_1RA1RE_1RC0RG_0RD0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RF_1LD0RB_1LA1LE_1LC0LG_0LD0RC_---0LB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1832_07 : ~halts (TM_from_str "1RB1LE_1LC1RA_0LD1LB_1RA0LB_1LG0RF_0RA1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LA_0RD1RB_1LA0RB_1RG0LF_0LA1LE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1832_08 : ~halts (TM_from_str "1RB1LE_1LC1RD_0LD0LC_0LE1RG_1RE0RF_0RA1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0RD0RC_0RE1LG_1LE0LF_0LA1LC_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1832_09 : ~halts (TM_from_str "1RB1LE_1LC1RF_1LD0RD_0RA1LD_1RF0LF_0RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1RD0LD_0LA1RD_1LF0RF_0LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1832_10 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1RF_1LB1RE_0LA1LA_1RG0RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD1LF_1RB1LE_0RA1RA_1LG0LC_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1832_11 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD0LE_1RF0RA_0LC0RG_0RC0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD0RE_1LF0LA_0RC0LG_0LC0LD_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1832_12 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD1RC_0LF1LA_1LC1LG_0RB0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD1LC_0RF1RA_1RC1RG_0LB0RF_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1832_13 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD1RC_1RG1LA_1RF0LD_0LE0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD1LC_1LG1RA_1LF0RD_0RE0RF_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1832_14 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD---_0LA1LA_1RF0RF_1LE0LD_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD---_0RA1RA_1LF0LF_1RE0RD_0LD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1832_15 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD---_1LB1LA_1RF0LD_1RC0LF_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD---_1RB1RA_1LF0RD_1LC0RF_0RB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1832_16 : ~halts (TM_from_str "1RB1LE_1RC1RB_0LD0RF_---0LA_0LF0LD_1RB0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_0RD0LF_---0RA_0RF0RD_1LB0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1832_17 : ~halts (TM_from_str "1RB1LE_1RC1RB_0RD0LF_1LE1RG_1LA0LE_0LC1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_0LD0RF_1RE1LG_1RA0RE_0RC1LF_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1832_18 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD1RB_1RG0LA_0LF0LD_1LD0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD1LB_1LG0RA_0RF0RD_1RD0RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1832_19 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RG_---0LA_1LA1RG_1RG0LC_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD0LG_---0RA_1RA1LG_1LG0RC_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1832_20 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD---_1LA1LF_0LE0RD_1LD0LD_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD---_1RA1RF_0RE0LD_1RD0RD_1LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1832_21 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD1RD_1LA0RF_0LF0LA_1RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD1LD_1RA0LF_0RF0RA_1LA0RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1832_22 : ~halts (TM_from_str "1RB1LF_0LC---_1RG1LD_1RE0LC_1RG0LF_0RD1LC_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC---_1LG1RD_1LE0RC_1LG0RF_0LD1RC_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1832_23 : ~halts (TM_from_str "1RB1LF_0RC---_0RD1RD_1RE0LA_1LA0RD_1LG1LB_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD1LD_1LE0RA_1RA0LD_1RG1RB_1RD1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1832_24 : ~halts (TM_from_str "1RB1LF_0RC---_0RD1RD_1RE0LA_1LC0RG_0LE0LD_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD1LD_1LE0RA_1RC0LG_0RE0RD_1RF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
