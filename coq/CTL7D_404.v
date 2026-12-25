(* CTL7D_404.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 404) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_404_00 : ~halts (TM_from_str "1RB0LF_1LB0RC_0RG1RD_1LE0RC_0LA0LF_1LE---_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0LC_0LG1LD_1RE0LC_0RA0RF_1RE---_1RB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_404_01 : ~halts (TM_from_str "1RB0LF_1LB0RC_1RD1LA_1LE0RC_1LA1LE_1LE0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0LC_1LD1RA_1RE0LC_1RA1RE_1RE0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_404_02 : ~halts (TM_from_str "1RB0LF_1LB1RC_1RB0RD_1LE0RF_0LA0LF_1LC0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1LC_1LB0LD_1RE0LF_0RA0RF_1RC0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_404_03 : ~halts (TM_from_str "1RB0LF_1LC---_0RA0LD_1RE1LC_1LE1LD_1RF0RG_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_0LA0RD_1LE1RC_1RE1RD_1LF0LG_1LC1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_404_04 : ~halts (TM_from_str "1RB0LF_1LC---_0RD1RC_0RE1RA_1LE0LA_1LD0LG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_0LD1LC_0LE1LA_1RE0RA_1RD0RG_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_404_05 : ~halts (TM_from_str "1RB0LF_1LC---_0RD1RC_1LE0RC_0LA1LA_0LE1LG_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_0LD1LC_1RE0LC_0RA1RA_0RE1RG_1LD1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_404_06 : ~halts (TM_from_str "1RB0LF_1LC---_0RE0LD_1RE0LC_0LF1RG_1RC1LF_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_0LE0RD_1LE0RC_0RF1LG_1LC1RF_1LD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_404_07 : ~halts (TM_from_str "1RB0LF_1LC---_1LD0RC_1RE0RF_0RG1LA_1RE0LE_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1RD0LC_1LE0LF_0LG1RA_1LE0RE_1RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_404_08 : ~halts (TM_from_str "1RB0LF_1LC---_1LE0RD_1RG1RC_1RC0LF_0LG0LC_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1RE0LD_1LG1LC_1LC0RF_0RG0RC_1LA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_404_09 : ~halts (TM_from_str "1RB0LF_1LC---_1LE1RD_0RE0RC_0LA1RG_1LE0RB_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1RE1LD_0LE0LC_0RA1LG_1RE0LB_0LF0RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_404_10 : ~halts (TM_from_str "1RB0LF_1LC---_1LE1RD_0RE0RC_0LA1RG_1LE0RB_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1RE1LD_0LE0LC_0RA1LG_1RE0LB_1LF0RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_404_11 : ~halts (TM_from_str "1RB0LF_1LC---_1RD1LC_1RE0RC_1LA0LA_1LC1LG_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LD1RC_1LE0LC_1RA0RA_1RC1RG_1RE1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_404_12 : ~halts (TM_from_str "1RB0LF_1LC---_1RD1RD_1RG1RE_1LF0RC_1RA0LA_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LD1LD_1LG1LE_1RF0LC_1LA0RA_0RG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_404_13 : ~halts (TM_from_str "1RB0LF_1LC---_1RD1RD_1RG1RE_1LF0RC_1RD0LA_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LD1LD_1LG1LE_1RF0LC_1LD0RA_1RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_404_14 : ~halts (TM_from_str "1RB0LF_1LC0LA_---0LD_1LE1LD_1RF0LB_1RA1RG_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_---0RD_1RE1RD_1LF0RB_1LA1LG_0LF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_404_15 : ~halts (TM_from_str "1RB0LF_1LC0LA_0RD1LB_0RA1RE_0RG0RF_0LC1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_0LD1RB_0LA1LE_0LG0LF_0RC1LD_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_404_16 : ~halts (TM_from_str "1RB0LF_1LC0LA_0RD1LC_1LA0RE_1RG1RD_0LE---_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_0LD1RC_1RA0LE_1LG1LD_0RE---_1RB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_404_17 : ~halts (TM_from_str "1RB0LF_1LC0LA_0RE1RD_1LF1RC_1LB1RG_1RG1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_0LE1LD_1RF1LC_1RB1LG_1LG1RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_404_18 : ~halts (TM_from_str "1RB0LF_1LC0LA_1RD0LB_1RE0RD_1RB1LF_0LE0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_1LD0RB_1LE0LD_1LB1RF_0RE0LG_---1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_404_19 : ~halts (TM_from_str "1RB0LF_1LC0LB_1LG0RD_---1RE_1RF1RA_1RC1LF_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RB_1RG0LD_---1LE_1LF1LA_1LC1RF_1LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_404_20 : ~halts (TM_from_str "1RB0LF_1LC0LB_1RD0LB_0RG1RE_1RF---_0LD0RC_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RB_1LD0RB_0LG1LE_1LF---_0RD0LC_1LA1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_404_21 : ~halts (TM_from_str "1RB0LF_1LC0LB_1RD0LB_0RG1RE_1RF---_0LD0RC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RB_1LD0RB_0LG1LE_1LF---_0RD0LC_1LA1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_404_22 : ~halts (TM_from_str "1RB0LF_1LC0LB_1RD1LA_0RB1RE_1RD0RG_---1LA_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RB_1LD1RA_0LB1LE_1LD0LG_---1RA_1LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_404_23 : ~halts (TM_from_str "1RB0LF_1LC0LB_1RD1LA_0RB1RE_1RD0RG_---1LA_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RB_1LD1RA_0LB1LE_1LD0LG_---1RA_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_404_24 : ~halts (TM_from_str "1RB0LF_1LC0LB_1RD1LA_0RE0RC_1RG1RF_0RB---_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RB_1LD1RA_0LE0LC_1LG1LF_0LB---_1RB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
