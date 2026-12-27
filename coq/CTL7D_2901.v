(* CTL7D_2901.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2901) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2901_00 : ~halts (TM_from_str "1RB0RG_1LB0RC_0LE0LD_1LC1LE_1RF1LD_0RG1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB0LC_0RE0RD_1RC1RE_1LF1RD_0LG1RC_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2901_01 : ~halts (TM_from_str "1RB0RG_1LC---_---0LD_1RE0LE_1RF1LC_1LG0LA_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_---0RD_1LE0RE_1LF1RC_1RG0RA_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2901_02 : ~halts (TM_from_str "1RB0RG_1LC---_1LG0LD_0RE0RE_1RF0LF_1RC1LA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RG0RD_0LE0LE_1LF0RF_1LC1RA_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2901_03 : ~halts (TM_from_str "1RB0RG_1LC---_1RG1LD_1LE0LD_0RF0LA_1RA1LB_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LG1RD_1RE0RD_0LF0RA_1LA1RB_0LE1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2901_04 : ~halts (TM_from_str "1RB0RG_1LC0LB_1RE0LD_1LB1RE_0RD1RF_0RC1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_1LE0RD_1RB1LE_0LD1LF_0LC1LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2901_05 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RD1RC_1LE0RA_1RF0LF_1LC0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1LD1LC_1RE0LA_1LF0RF_1RC0RE_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2901_06 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RD0LB_0LE0RC_1RF0RE_1LB0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1LD0RB_0RE0LC_1LF0LE_1RB0LA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2901_07 : ~halts (TM_from_str "1RB0RG_1LC0RA_---0LD_1RE0LD_1RF1LC_0LG1RB_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_---0RD_1LE0RD_1LF1RC_0RG1LB_1RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2901_08 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LA1LD_1LE1RF_1RF1LC_---0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RA1RD_1RE1LF_1LF1RC_---0RG_1LD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2901_09 : ~halts (TM_from_str "1RB0RG_1LC0RF_---1LD_0LE0LE_1LA1LD_1RA1LF_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_---1RD_0RE0RE_1RA1RD_1LA1RF_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2901_10 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD0LB_1RE0LC_1LB0RD_1LB1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD0RB_1LE0RC_1RB0LD_1RB1LA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2901_11 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1LC_0LE0LB_0RA1LE_---0RA_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1RC_0RE0RB_0LA1RE_---0LA_0RA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2901_12 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD0LC_0LE0RC_1RA1LA_1RE---_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LD0RC_0RE0LC_1LA1RA_1LE---_0RG0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2901_13 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_0RB0LC_1RA1RB_1RE0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LE0RD_0LB0RC_1LA1LB_1LE0RC_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2901_14 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_0RB0LC_1RA1RB_1RE1RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LE0RD_0LB0RC_1LA1LB_1LE1LE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2901_15 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RE_1LF0LC_0RF0LA_0RE1LD_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LE_1RF0RC_0LF0RA_0LE1RD_1LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2901_16 : ~halts (TM_from_str "1RB0RG_1RC0LB_1RD0RA_0RE0RB_1LF1RF_0LF1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1LD0LA_0LE0LB_1RF1LF_0RF1RB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2901_17 : ~halts (TM_from_str "1RB0RG_1RC0LC_0LD0RC_0LE1LD_1RF0RC_1RA1LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_0RD0LC_0RE1RD_1LF0LC_1LA1RF_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2901_18 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD1RF_1RA0LE_1LD0LD_1RG---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_1RD1LF_1LA0RE_1RD0RD_1LG---_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2901_19 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RA_1LB0LC_1RF0LF_1RD1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD0LA_1RB0RC_1LF0RF_1LD1RE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2901_20 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD1RC_1RE0RA_1LB0LD_1LE1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD1LC_1LE0LA_1RB0RD_1RE1RF_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2901_21 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LC0LD_1RE0LE_1RF1LE_0LB0RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RC0RD_1LE0RE_1LF1RE_0RB0LC_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2901_22 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RB_1LB1LE_0LD0LF_0LE---_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LB_1RB1RE_0RD0RF_0RE---_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2901_23 : ~halts (TM_from_str "1RB0RG_1RC0RB_1RD0RC_1RE0RA_1LF0LE_1RD0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LB_1LD0LC_1LE0LA_1RF0RE_1LD0RE_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2901_24 : ~halts (TM_from_str "1RB0RG_1RC0RC_1RD0RG_0LE---_1LG0LF_0LB1LE_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LC_1LD0LG_0RE---_1RG0RF_0RB1RE_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
