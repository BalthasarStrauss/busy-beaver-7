(* CTL7D_1917.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1917) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1917_00 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RA_1LC1LE_0LD1LF_0RB0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB0LA_1RC1RE_0RD1RF_0LB0RG_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1917_01 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RA_1LE0LE_1RC0LG_0RE1RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB0LA_1RE0RE_1LC0RG_0LE1LC_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1917_02 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB1RA_1LE0LB_1LC0RA_0RG0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB1LA_1RE0RB_1RC0LA_0LG0LC_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1917_03 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB1RA_1LE0RD_0LF---_0LG1RA_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB1LA_1RE0LD_0RF---_0RG1LA_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1917_04 : ~halts (TM_from_str "1RB1RF_1RC1LD_1RD0LF_0RE1RE_1LC1RA_1RG0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1LD0RF_0LE1LE_1RC1LA_1LG0RC_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1917_05 : ~halts (TM_from_str "1RB1RF_1RC1LD_1RD0RE_1LE1LB_1RA0LD_1RG0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1LD0LE_1RE1RB_1LA0RD_1LG0RC_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1917_06 : ~halts (TM_from_str "1RB1RF_1RC1LD_1RD1LG_0RE0LE_1LF0LC_1LB0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1LD1RG_0LE0RE_1RF0RC_1RB0LD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1917_07 : ~halts (TM_from_str "1RB1RF_1RC1LD_1RD1RA_1LE0LG_0LE0LA_0RD---_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1LD1LA_1RE0RG_0RE0RA_0LD---_0LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1917_08 : ~halts (TM_from_str "1RB1RF_1RC1LD_1RD1RA_1LE1LF_0RC0LD_0LE1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1LD1LA_1RE1RF_0LC0RD_0RE1LG_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1917_09 : ~halts (TM_from_str "1RB1RF_1RC1LE_0LD0RG_---0LB_1RF1LB_0RD0LE_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_0RD0LG_---0RB_1LF1RB_0LD0RE_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1917_10 : ~halts (TM_from_str "1RB1RF_1RC1LE_0LD0RG_1LF1LB_1RA1LD_1RE0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_0RD0LG_1RF1RB_1LA1RD_1LE0RE_---1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1917_11 : ~halts (TM_from_str "1RB1RF_1RC1LE_0RD0LC_1LE1LF_0LB1LB_1RA0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_0LD0RC_1RE1RF_0RB1RB_1LA0LG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1917_12 : ~halts (TM_from_str "1RB1RF_1RC1LE_0RD0LC_1RE1LF_0LB1LB_1RA0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_0LD0RC_1LE1RF_0RB1RB_1LA0LG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1917_13 : ~halts (TM_from_str "1RB1RF_1RC1LE_0RD0LG_1RE0RA_0LA0LE_1RG---_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_0LD0RG_1LE0LA_0RA0RE_1LG---_1RE0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1917_14 : ~halts (TM_from_str "1RB1RF_1RC1LE_0RD0RC_0LE1RA_0LB0LF_0LC1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_0LD0LC_0RE1LA_0RB0RF_0RC1LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1917_15 : ~halts (TM_from_str "1RB1RF_1RC1LE_0RD1RA_1LE1RE_1LB0LB_1RG0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_0LD1LA_1RE1LE_1RB0RB_1LG0LA_---0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1917_16 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD0LF_0LE0LD_1RE1LC_1RC1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1RD0RF_0RE0RD_1LE1RC_1LC1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1917_17 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD1LC_1RA1RB_1LC0LB_---0RG_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1RD1RC_1LA1LB_1RC0RB_---0LG_1LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1917_18 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD1RE_1RF1LC_---0LD_0RA1RG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1RD1LE_1LF1RC_---0RD_0LA1LG_1RA0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1917_19 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD1RE_1RF1LC_---0LD_0RA1RG_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1RD1LE_1LF1RC_---0RD_0LA1LG_1LG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1917_20 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD1RE_1RF1LC_---0LD_0RA1RG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1RD1LE_1LF1RC_---0RD_0LA1LG_1LG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1917_21 : ~halts (TM_from_str "1RB1RF_1RC1LE_1RD0RA_1LE0LD_1LB1LC_0RG0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1LD0LA_1RE0RD_1RB1RC_0LG0LC_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1917_22 : ~halts (TM_from_str "1RB1RF_1RC1LF_0RD1RB_0RE1LB_1LA0RG_1LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RF_0LD1LB_0LE1RB_1RA0LG_1RC0RF_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1917_23 : ~halts (TM_from_str "1RB1RF_1RC1LF_1LD0LC_1LA0LE_1RG0RC_0RG0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RF_1RD0RC_1RA0RE_1LG0LC_0LG0LA_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1917_24 : ~halts (TM_from_str "1RB1RF_1RC1LF_1LD0LC_1LA0LE_1RG1RD_0RG0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RF_1RD0RC_1RA0RE_1LG1LD_0LG0LA_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
