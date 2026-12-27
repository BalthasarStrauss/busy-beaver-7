(* CTL7D_4554.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4554) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4554_00 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LE0LD_1RE1LG_0RF1LA_0RF1RC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RE0RD_1LE1RG_0LF1RA_0LF1LC_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4554_01 : ~halts (TM_from_str "1RB0LA_1LC0LF_0LC1RD_1LA1LE_---0LD_0LD1RG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_0RC1LD_1RA1RE_---0RD_0RD1LG_0LG0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4554_02 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LA0LD_1RE---_0RF---_0RF0RB_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RA0RD_1LE---_0LF---_0LF0LB_0RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4554_03 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LG0LD_1RE---_0RE1RF_1LG0LB_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RG0RD_1LE---_0LE1LF_1RG0RB_0LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4554_04 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RD0LB_1RF0LE_0LD1RG_0RG---_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0LD0RB_1LF0RE_0RD1LG_0LG---_1RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4554_05 : ~halts (TM_from_str "1RB0LB_0LC1RC_0RD1RD_1LE1RB_1LG0LF_1LA1LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LC_0LD1LD_1RE1LB_1RG0RF_1RA1RF_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4554_06 : ~halts (TM_from_str "1RB0LB_1LC0LA_0RE0LD_1LA1RE_1LD0RF_1RD0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_0LE0RD_1RA1LE_1RD0LF_1LD0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4554_07 : ~halts (TM_from_str "1RB0LB_1LC0LB_0LE0RD_1RE1RD_1RF1LG_1RC1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RB_0RE0LD_1LE1LD_1LF1RG_1LC1RF_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4554_08 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LA0RD_1LD1LE_1RC0LF_---0RC_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1RA0LD_1RD1RE_1LC0RF_---0LC_1RC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4554_09 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LA0LD_1LA1LD_0RF1RG_---1RB_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RA0RD_1RA1RD_0LF1LG_---1LB_0RF1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4554_10 : ~halts (TM_from_str "1RB0LC_1LA0LF_0RD0LG_1RE---_0RB1RC_1RD1RB_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RF_0LD0RG_1LE---_0LB1LC_1LD1LB_1RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4554_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB---_0RD0RE_1LF0LC_0LF1LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB---_0LD0LE_1RF0RC_0RF1RG_1RC0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4554_12 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD1LA_1LC---_0RE0RF_1LG1RC_0LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD1RA_1RC---_0LE0LF_1RG1LC_0RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4554_13 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LC1LD_1LE0LD_1LA0LG_0RF1RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0RC1RD_1RE0RD_1RA0RG_0LF1LE_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4554_14 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA0RG_0LD1LE_1LF0LE_1RG---_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA0LG_0RD1RE_1RF0RE_1LG---_1RB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4554_15 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RF_0LD1LE_0LA0LE_1RG0RB_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RA0LF_0RD1RE_0RA0RE_1LG0LB_0RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4554_16 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA0LG_1RE1LC_0RE1RF_1LG0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RA0RG_1LE1RC_0LE1LF_1RG0RA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4554_17 : ~halts (TM_from_str "1RB0LD_1RC0RB_0LA1LE_1LD0LE_1LC0RF_---0RG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_0RA1RE_1RD0RE_1RC0LF_---0LG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4554_18 : ~halts (TM_from_str "1RB0LE_0RC1LA_0RD---_1LE1RF_0LB1LA_0RG1RD_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_0LD---_1RE1LF_0RB1RA_0LG1LD_1LC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4554_19 : ~halts (TM_from_str "1RB0LE_1LC1LD_1RD1RC_0LA1LB_---1LF_0RG1LA_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RD_1LD1LC_0RA1RB_---1RF_0LG1RA_1RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4554_20 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RD1RB_1LA0RB_0LE1LF_0LG0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0LD1LB_1RA0LB_0RE1RF_0RG0RF_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4554_21 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1RB_0LA0LE_1LF1LD_0RG1RC_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD1LB_0RA0RE_1RF1RD_0LG1LC_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4554_22 : ~halts (TM_from_str "1RB0LE_1RC1RD_1RD0RG_0LA0RB_0RF1LF_1LA0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1LD0LG_0RA0LB_0LF1RF_1RA0RB_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4554_23 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0LD_0LC1RG_1RC---_0LF1LD_0RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA0RD_0RC1LG_1LC---_0RF1RD_0LG0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4554_24 : ~halts (TM_from_str "1RB0LF_0LC1LG_1LC0LD_0LE1LD_1RF---_1RA1LC_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RG_1RC0RD_0RE1RD_1LF---_1LA1RC_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
