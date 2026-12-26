(* CTL7D_1574.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1574) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1574_00 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LA0LD_0LE1LC_0LA1RF_0RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RA0RD_0RE1RC_0RA1LF_0LE1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1574_01 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LA0LD_0RG1LE_---0LF_0LG1LC_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RA0RD_0LG1RE_---0RF_0RG1RC_0RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1574_02 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LA0RF_1RE1LD_1LB0LE_1RG1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RA0LF_1LE1RD_1RB0RE_1LG1RG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1574_03 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LB0RF_1LE---_1RD0LB_1RG0RB_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RB0LF_1RE---_1LD0RB_1LG0LB_0LE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1574_04 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LD0RF_1RE1LD_1LB0LE_1RG1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RD0LF_1LE1RD_1RB0RE_1LG1RG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1574_05 : ~halts (TM_from_str "1RB1RD_1RC0LB_0LD---_1LG1RE_0RF1RF_1RD1RA_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RB_0RD---_1RG1LE_0LF1LF_1LD1LA_1RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1574_06 : ~halts (TM_from_str "1RB1RD_1RC0LB_0LD0RG_---1LE_0RF1LA_1LG1RA_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RB_0RD0LG_---1RE_0LF1RA_1RG1LA_1LE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1574_07 : ~halts (TM_from_str "1RB1RD_1RC0LB_0RD0LG_1LE0RE_0RA0LF_1LD---_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RB_0LD0RG_1RE0LE_0LA0RF_1RD---_1RB1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1574_08 : ~halts (TM_from_str "1RB1RD_1RC0LB_0RD0RG_1LE0RF_1LB0LG_1RA1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RB_0LD0LG_1RE0LF_1RB0RG_1LA1LE_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1574_09 : ~halts (TM_from_str "1RB1RD_1RC0LB_1LD1LB_1RE0LC_1RF0RD_1RG1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RB_1RD1RB_1LE0RC_1LF0LD_1LG1RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1574_10 : ~halts (TM_from_str "1RB1RD_1RC0LB_1LD1RG_1RE0LD_1RF---_1LB0RB_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RB_1RD1LG_1LE0RD_1LF---_1RB0LB_1LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1574_11 : ~halts (TM_from_str "1RB1RD_1RC0LC_0LD0LF_0RE1LB_1RA0RD_1LG1LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_0RD0RF_0LE1RB_1LA0LD_1RG1RE_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1574_12 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LA0LE_1LC1RF_1LG1RF_0RA---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RD_0RA0RE_1RC1LF_1RG1LF_0LA---_0LE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1574_13 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LA0RC_1RE1LF_0LD0RG_1LB0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RD_0RA0LC_1LE1RF_0RD0LG_1RB0RB_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1574_14 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LA0RA_0LG0LE_1RF1LF_1RA0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RD_1RA0LA_0RG0RE_1LF1RF_1LA0RB_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1574_15 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RA_1LF0LE_0LB---_0LG0RF_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RD_1RB0LA_1RF0RE_0RB---_0RG0LF_0LC0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1574_16 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RA_1LF0LE_1RF---_0LG0RF_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RD_1RB0LA_1RF0RE_1LF---_0RG0LF_0LC0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1574_17 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RE_1LG0LE_1RF1LB_1LF1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RD_1RB0LE_1RG0RE_1LF1RB_1RF1RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1574_18 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RF_1RE0LB_0RA0RA_1RG---_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RD_1RB0LF_1LE0RB_0LA0LA_1LG---_0LD0RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1574_19 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LD0LC_1RE1LB_0LF1RF_1RG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RD_1RD0RC_1LE1RB_0RF1LF_1LG0LA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1574_20 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LD1LF_1RG0LE_1LC1LB_---1LA_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RD_1RD1RF_1LG0RE_1RC1RB_---1RA_1LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1574_21 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0LE_1LB1RF_1LG1RF_0RA---_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0RE_1RB1LF_1RG1LF_0LA---_0LD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1574_22 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LA0LD_0LE1LC_0LA1RF_0LF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RA0RD_0RE1RC_0RA1LF_0RF1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1574_23 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LA0LD_0LE1LC_0LA1RF_0RE0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RA0RD_0RE1RC_0RA1LF_0LE0LG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1574_24 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LA0LD_0LE1LC_0LA1RF_0RE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RA0RD_0RE1RC_0RA1LF_0LE1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
