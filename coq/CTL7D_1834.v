(* CTL7D_1834.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1834) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1834_00 : ~halts (TM_from_str "1RB1LF_1RC0RE_0RD0RG_1LE---_1LA1RC_1RE0LG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_0LD0LG_1RE---_1RA1LC_1LE0RG_0LD0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1834_01 : ~halts (TM_from_str "1RB1LF_1RC1RC_1RD0LG_0LE0LE_1LF1LE_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1LD0RG_0RE0RE_1RF1RE_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1834_02 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD1RE_0RE0LC_1RA0RD_0LA1LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD1LE_0LE0RC_1LA0LD_0RA1RA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1834_03 : ~halts (TM_from_str "1RB1LG_0LB1RC_0RD1RF_1LE0RB_1LF1LG_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1LC_0LD1LF_1RE0LB_1RF1RG_1LA0RF_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1834_04 : ~halts (TM_from_str "1RB1LG_0RC0LD_0LD0RA_1RE0LE_1LF0LA_1LB0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_0RD0LA_1LE0RE_1RF0RA_1RB0RD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1834_05 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0RA_1LB0LF_0LD---_1LD1RG_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD0LA_1RB0RF_0RD---_1RD1LG_0LF0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1834_06 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RB_0LE0LD_1LA0LF_1RC---_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_1RD1LB_0RE0RD_1RA0RF_1LC---_0RA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1834_07 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA1RA_0LE0LF_0LF1LC_1RB1LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA1LA_0RE0RF_0RF1RC_1LB1RD_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1834_08 : ~halts (TM_from_str "1RB1LG_0RC1RB_0RD0RE_1RE1LD_1LF1RG_---0LD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_0LD0LE_1LE1RD_1RF1LG_---0RD_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1834_09 : ~halts (TM_from_str "1RB1LG_0RC1RG_1RD0LF_0RE1RA_1LF---_1LC0LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LG_1LD0RF_0LE1LA_1RF---_1RC0RC_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1834_10 : ~halts (TM_from_str "1RB1LG_1LC0LB_---1LD_0LE0LD_1RF1RA_1RE0RE_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RB_---1RD_0RE0RD_1LF1LA_1LE0LE_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1834_11 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RD1LB_0LF1RE_0RA0RF_0LB1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RD_1LD1RB_0RF1LE_0LA0LF_0RB1RA_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1834_12 : ~halts (TM_from_str "1RB1LG_1LC0LE_0LF1LD_1LE1LC_1RE0RF_1RA0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_0RF1RD_1RE1RC_1LE0LF_1LA0RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1834_13 : ~halts (TM_from_str "1RB1LG_1LC0LF_0LE1LD_1LB1LC_1RA0LA_---0RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_0RE1RD_1RB1RC_1LA0RA_---0LE_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1834_14 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA0LD_0RC1LC_1LF0RD_1RG---_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA0RD_0LC1RC_1RF0LD_1LG---_0RA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1834_15 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_1LE1LA_1LA0LB_1LB1RA_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_---0RD_1RE1RA_1RA0RB_1RB1LA_0RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1834_16 : ~halts (TM_from_str "1RB1LG_1LC1LF_1LD0LC_0RE0LA_---1RF_0RA0RD_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RF_1RD0RC_0LE0RA_---1LF_0LA0LD_1LE1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1834_17 : ~halts (TM_from_str "1RB1LG_1LC1RC_1RF1LD_0LE0RF_0RB---_1LB0RA_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LC_1LF1RD_0RE0LF_0LB---_1RB0LA_1LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1834_18 : ~halts (TM_from_str "1RB1LG_1LC1RC_1RF1LD_0LE1LC_1RA0LA_1LD0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LC_1LF1RD_0RE1RC_1LA0RA_1RD0LB_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1834_19 : ~halts (TM_from_str "1RB1LG_1LC1RE_---0LD_1LA1RF_1RF0RF_0RA0LC_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_---0RD_1RA1LF_1LF0LF_0LA0RC_1LC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1834_20 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD---_0RE0LB_1RF1LE_0LA1RA_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0LD---_0LE0RB_1LF1RE_0RA1LA_1RA0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1834_21 : ~halts (TM_from_str "1RB1LG_1RC0LG_1RD0LF_1LD0RE_---0RF_1RG1RA_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RG_1LD0RF_1RD0LE_---0LF_1LG1LA_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1834_22 : ~halts (TM_from_str "1RB1LG_1RC0RA_1RD1RA_1LE0RG_---0LF_0LB1LF_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1LD1LA_1RE0LG_---0RF_0RB1RF_1LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1834_23 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD1LA_1LA0LE_0RG1LF_1RG---_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD1RA_1RA0RE_0LG1RF_1LG---_0RC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1834_24 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD1RE_1RF1LC_0RB0LE_1RA0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD1LE_1LF1RC_0LB0RE_1LA0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
