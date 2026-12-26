(* CTL7D_1628.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1628) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1628_00 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB1LF_0LE1RE_---0RF_1LC1RG_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB1RF_0RE1LE_---0LF_1RC1LG_1LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1628_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LA_0RE0RF_1RA0RC_0RG---_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA0RA_0LE0LF_1LA0LC_0LG---_1LD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1628_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0RF_0RE1LD_1RC0LB_1RE0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB0LF_0LE1RD_1LC0RB_1LE0LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1628_03 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA0LA_1LB0RE_1RF1RB_1RB0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA0RA_1RB0LE_1LF1LB_1LB0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1628_04 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RD0LG_0LE0RE_1RF1LE_1LF1LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LD0RG_0RE0LE_1LF1RE_1RF1RB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1628_05 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_1RB0RG_0RF0RF_1RD1RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_1LB0LG_0LF0LF_1LD1LB_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1628_06 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LE_0RE1RC_1LF0RD_1LG---_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RE_0LE1LC_1RF0LD_1RG---_0RG1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1628_07 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD---_0RE0LE_0RC1LF_1RG1LD_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD---_0LE0RE_0LC1RF_1LG1RD_0LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1628_08 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LA_0RE0LF_1RF1LC_1RB0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0RA_0LE0RF_1LF1RC_1LB0LG_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1628_09 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LA_1LE---_1RG1LA_0RG0LG_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0RA_1RE---_1LG1RA_0LG0RG_0LD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1628_10 : ~halts (TM_from_str "1RB0LC_1LB0RC_1RE0LD_1LC0LF_1RB1LA_1LA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB0LC_1LE0RD_1RC0RF_1LB1RA_1RA1RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1628_11 : ~halts (TM_from_str "1RB0LC_1LB1LC_1RD1LG_1LB0RE_---1RF_1RD0RC_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RC_1LD1RG_1RB0LE_---1LF_1LD0LC_1LE0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1628_12 : ~halts (TM_from_str "1RB0LC_1LC---_0LA1LD_1RE0LF_1LG0RD_1RD1LA_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_0RA1RD_1LE0RF_1RG0LD_1LD1RA_1RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1628_13 : ~halts (TM_from_str "1RB0LC_1LC---_1LG1LD_1LE0RE_1RF1LB_1LF1RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1RG1RD_1RE0LE_1LF1RB_1RF1LG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1628_14 : ~halts (TM_from_str "1RB0LC_1LC0LB_1RD1LA_---1RE_1LF0RG_0RB1RF_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RB_1LD1RA_---1LE_1RF0LG_0LB1LF_1LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1628_15 : ~halts (TM_from_str "1RB0LC_1LC0RC_1RF1LD_0LE1LG_1RC0LD_---0RG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LC_1LF1RD_0RE1RG_1LC0RD_---0LG_1LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1628_16 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA0LD_1LC0LF_0RD0LC_1RG---_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RA0RD_1RC0RF_0LD0RC_1LG---_0LG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1628_17 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF0LD_1LA0LA_0RB1LG_1RE---_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RF0RD_1RA0RA_0LB1RG_1LE---_0LD1RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1628_18 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF0LD_1LA0LA_0RB1LG_1RG---_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RF0RD_1RA0RA_0LB1RG_1LG---_0RD1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1628_19 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0LD_0LE0RD_1LA1LG_0RB1LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE0RD_0RE0LD_1RA1RG_0LB1RA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1628_20 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RA1LD_1LE1LC_1LA1RA_1RG1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LA1RD_1RE1RC_1RA1LA_1LG1LB_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1628_21 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LD0LC_1RE0LC_0RA0LF_---1RD_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1RD0RC_1LE0RC_0LA0RF_---1LD_0LB0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1628_22 : ~halts (TM_from_str "1RB0LC_1LC1LB_---1LD_0LE1RE_1RE0RF_1RG1RF_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RB_---1RD_0RE1LE_1LE0LF_1LG1LF_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1628_23 : ~halts (TM_from_str "1RB0LC_1LC1LB_0LE0LD_1LB0LA_1LF0RG_0RE---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RB_0RE0RD_1RB0RA_1RF0LG_0LE---_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1628_24 : ~halts (TM_from_str "1RB0LC_1LC1LD_1RE1LA_1LE1RE_1LC1RF_0RG0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RD_1LE1RA_1RE1LE_1RC1LF_0LG0LD_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
