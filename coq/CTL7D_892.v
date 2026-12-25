(* CTL7D_892.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 892) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_892_00 : ~halts (TM_from_str "1RB1LB_1LC0LE_1LG0RD_0RE1RD_1LF0LA_1LA1LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RE_1RG0LD_0LE1LD_1RF0RA_1RA1RF_0RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_892_01 : ~halts (TM_from_str "1RB1LB_1LC0LE_1LG0RD_0RE1RD_1LF0LA_1LA1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RE_1RG0LD_0LE1LD_1RF0RA_1RA1RF_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_892_02 : ~halts (TM_from_str "1RB1LB_1LC0LF_0RD0LB_1RA1RE_0RD1RG_1LE---_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RF_0LD0RB_1LA1LE_0LD1LG_1RE---_0LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_892_03 : ~halts (TM_from_str "1RB1LB_1LC0LF_1RD0LB_1RE0RC_0RF1RC_1LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RF_1LD0RB_1LE0LC_0LF1LC_1RB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_892_04 : ~halts (TM_from_str "1RB1LB_1LC0LG_1RD0LB_1RE0RC_1RF---_1RA0RA_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RG_1LD0RB_1LE0LC_1LF---_1LA0LA_0LA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_892_05 : ~halts (TM_from_str "1RB1LB_1LC0RC_1LD0LC_1RE0LB_1RF0RD_1RA0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LC_1RD0RC_1LE0RB_1LF0LD_1LA0LG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_892_06 : ~halts (TM_from_str "1RB1LB_1LC0RC_1RE0LD_0RB1LG_---0RF_1RA0LF_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LC_1LE0RD_0LB1RG_---0LF_1LA0RF_0RD1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_892_07 : ~halts (TM_from_str "1RB1LB_1LC0RC_1RE1LD_0LC0RA_0LF0RA_---1RG_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LC_1LE1RD_0RC0LA_0RF0LA_---1LG_0LF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_892_08 : ~halts (TM_from_str "1RB1LB_1LC0RC_1RE1LD_0LC0RA_0RF0RA_---1RG_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LC_1LE1RD_0RC0LA_0LF0LA_---1LG_0LF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_892_09 : ~halts (TM_from_str "1RB1LB_1LC0RC_1RE1LD_0LC1LC_0RF0RA_---1RG_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LC_1LE1RD_0RC1RC_0LF0LA_---1LG_0LF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_892_10 : ~halts (TM_from_str "1RB1LB_1LC0RC_1RE1LD_1RB0LG_1RF1RA_1RD---_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LC_1LE1RD_1LB0RG_1LF1LA_1LD---_1RC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_892_11 : ~halts (TM_from_str "1RB1LB_1LC0RC_1RG0LD_1RE1LD_0RF1LC_1RA0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LC_1LG0RD_1LE1RD_0LF1RC_1LA0RF_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_892_12 : ~halts (TM_from_str "1RB1LB_1LC0RD_---1LD_0LE1LA_0RA0LF_1RA0LG_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_---1RD_0RE1RA_0LA0RF_1LA0RG_1RF1LG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_892_13 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LD_1RE0LE_0RB0LF_---1LG_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_0RA1RD_1LE0RE_0LB0RF_---1RG_1LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_892_14 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LD1LB_1RE0LC_0RF---_0RC0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_0RD1RB_1LE0RC_0LF---_0LC0LG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_892_15 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LD0RD_0LE1LD_1RF0LF_0RB1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_1RD0LD_0RE1RD_1LF0RF_0LB1RG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_892_16 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LG1LA_1RE1LD_---1RF_0RB0LA_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_1RG1RA_1LE1RD_---1LF_0LB0RA_1RF1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_892_17 : ~halts (TM_from_str "1RB1LB_1LC0RD_1RA0RD_1RC0LE_1LD0LF_1LA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_1LA0LD_1LC0RE_1RD0RF_1RA1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_892_18 : ~halts (TM_from_str "1RB1LB_1LC0RE_---0LD_1LA0LD_1LF1RE_1RB1LG_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_---0RD_1RA0RD_1RF1LE_1LB1RG_0RF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_892_19 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LA0LD_1RA1LG_1LC0RF_1RB0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_0RA0RD_1LA1RG_1RC0LF_1LB0RD_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_892_20 : ~halts (TM_from_str "1RB1LB_1LC0RE_0RC1LD_1RA0LA_---1RF_1LF0LG_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_0LC1RD_1LA0RA_---1LF_1RF0RG_0RD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_892_21 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LD0LC_1RE0LG_---1RF_1LA1RA_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1RD0RC_1LE0RG_---1LF_1RA1LA_1RF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_892_22 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LE1RD_---0LE_1RF0LF_1RG1LD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1RE1LD_---0RE_1LF0RF_1LG1RD_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_892_23 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RE1LD_1RC1LA_0RF0LD_1RA0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1LE1RD_1LC1RA_0LF0RD_1LA0LG_---0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_892_24 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LA0LD_1RE0LC_1RB---_1RG0RD_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LF_1RA0RD_1LE0RC_1LB---_1LG0LD_1LB0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
