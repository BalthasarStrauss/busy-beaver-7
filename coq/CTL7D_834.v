(* CTL7D_834.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 834) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_834_00 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD1LE_1RE0LB_1LC1RF_---0LC_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LG_1LD1RE_1LE0RB_1RC1LF_---0RC_1LA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_834_01 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD1RC_1RE0LD_0LF1RA_1LD1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LG_1LD1LC_1LE0RD_0RF1LA_1RD1RF_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_834_02 : ~halts (TM_from_str "1RB1LA_1LA0LC_0LD1LC_1RE1RB_0RF0LG_---1RG_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0RC_0RD1RC_1LE1LB_0LF0RG_---1LG_0RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_834_03 : ~halts (TM_from_str "1RB1LA_1LA0LC_1LD0RC_1RE0LD_1RF0RB_1RA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0RC_1RD0LC_1LE0RD_1LF0LB_1LA0LG_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_834_04 : ~halts (TM_from_str "1RB1LA_1LA0LC_1RF0RD_1LE0LD_1RC0LE_1RA0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0RC_1LF0LD_1RE0RD_1LC0RE_1LA0LG_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_834_05 : ~halts (TM_from_str "1RB1LA_1LA0RC_---0RD_1LE1RE_0LF0RG_1LD1LB_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0LC_---0LD_1RE1LE_0RF0LG_1RD1RB_1LC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_834_06 : ~halts (TM_from_str "1RB1LA_1LA0RC_0RD1RD_1RB1LE_---0LF_1RG0LG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0LC_0LD1LD_1LB1RE_---0RF_1LG0RG_1LC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_834_07 : ~halts (TM_from_str "1RB1LA_1LA0RC_0RD1RD_1RB1LE_1RC0LF_1RE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0LC_0LD1LD_1LB1RE_1LC0RF_1LE0RG_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_834_08 : ~halts (TM_from_str "1RB1LA_1LA0RC_0RE1LD_0LA1RE_1LG1RF_0LD1RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0LC_0LE1RD_0RA1LE_1RG1LF_0RD1LC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_834_09 : ~halts (TM_from_str "1RB1LA_1LA0RC_0RE1LD_0LA1RE_1LG1RF_1LG1RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0LC_0LE1RD_0RA1LE_1RG1LF_1RG1LC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_834_10 : ~halts (TM_from_str "1RB1LA_1LA0RC_1LD0LC_1RE0LD_1RF0RC_1RA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0LC_1RD0RC_1LE0RD_1LF0LC_1LA0LG_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_834_11 : ~halts (TM_from_str "1RB1LA_1LA0RC_1LE0RD_1LE1RB_1LF1LG_0LA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0LC_1RE0LD_1RE1LB_1RF1RG_0RA0RE_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_834_12 : ~halts (TM_from_str "1RB1LA_1LA0RC_1LG1RD_1LE0RG_---1LF_0LA0LD_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0LC_1RG1LD_1RE0LG_---1RF_0RA0RD_0RC1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_834_13 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RF0LD_1RE1LG_1RC0RA_1RA0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0LC_1LF0RD_1LE1RG_1LC0LA_1LA0LD_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_834_14 : ~halts (TM_from_str "1RB1LA_1LA1RC_---0RD_0LB1RE_1RF0LG_1RA0RF_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1LC_---0LD_0RB1LE_1LF0RG_1LA0LF_1RE1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_834_15 : ~halts (TM_from_str "1RB1LA_1LA1RC_---0RD_0LE0RE_1LF1LG_0LA0LG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1LC_---0LD_0RE0LE_1RF1RG_0RA0RG_1LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_834_16 : ~halts (TM_from_str "1RB1LA_1LA1RC_---0RD_0LE1RD_0LF0RG_0LA1LE_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1LC_---0LD_0RE1LD_0RF0LG_0RA1RE_1RF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_834_17 : ~halts (TM_from_str "1RB1LA_1LA1RC_---0RD_1LE1RD_0RF0LA_0LA0LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1LC_---0LD_1RE1LD_0LF0RA_0RA0RG_0RF1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_834_18 : ~halts (TM_from_str "1RB1LA_1LA1RC_---0RD_1LE1RD_0RF0LA_1LB0LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1LC_---0LD_1RE1LD_0LF0RA_1RB0RG_0RF1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_834_19 : ~halts (TM_from_str "1RB1LA_1LA1RC_---0RD_1LE1RD_0RF0RG_0LA0LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1LC_---0LD_1RE1LD_0LF0LG_0RA0RG_0RF1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_834_20 : ~halts (TM_from_str "1RB1LA_1LA1RC_---1RD_1RB0LE_1LF1LE_0LG0LF_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1LC_---1LD_1LB0RE_1RF1RE_0RG0RF_1LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_834_21 : ~halts (TM_from_str "1RB1LA_1LA1RC_1LE1RD_1RE0LE_1RF0RE_1LG1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1LC_1RE1LD_1LE0RE_1LF0LE_1RG1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_834_22 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RF0LD_---1LE_1RA0LC_0LA0RG_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1LC_1LF0RD_---1RE_1LA0RC_0RA0LG_1LF0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_834_23 : ~halts (TM_from_str "1RB1LA_1LB0LC_0LD0LC_0LE1LA_1RE1RF_0RA0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RB0RC_0RD0RC_0RE1RA_1LE1LF_0LA0LG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_834_24 : ~halts (TM_from_str "1RB1LA_1LB0RC_---1RD_1LE0RG_1LF1RE_0RD0LF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RB0LC_---1LD_1RE0LG_1RF1LE_0LD0RF_1LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
