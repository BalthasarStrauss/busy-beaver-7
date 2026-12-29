(* CTL7D_6662.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6662) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6662_00 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0RG_1LA0LD_1RA1LE_1LE0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD0LG_1RA0RD_1LA1RE_1RE0LD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6662_01 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1RC_1LA0LD_1RA0RG_1LE0RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1LC_1RA0RD_1LA0LG_1RE0LD_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6662_02 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD0LA_0RE0RC_1LA1RB_1LG1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1LD0RA_0LE0LC_1RA1LB_1RG1RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6662_03 : ~halts (TM_from_str "1RB1LG_0LC---_1LF0RD_1LE0RC_0LC0LA_1RD0LF_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC---_1RF0LD_1RE0LC_0RC0RA_1LD0RF_0LB0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6662_04 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RD1LA_0RE1RF_1RF---_1RB0LB_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LD1RA_0LE1LF_1LF---_1LB0RB_0RA1LC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6662_05 : ~halts (TM_from_str "1RB1LG_1LC0RD_---1LD_0RE1RB_1LG1LF_1LA1LF_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_---1RD_0LE1LB_1RG1RF_1RA1RF_0RF1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6662_06 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0RD_0RB1RE_1LF1RG_---0LB_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0LD_0LB1LE_1RF1LG_---0RB_0LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6662_07 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LD1LC_0RE0LB_0RG1RF_0RC0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1RD1RC_0LE0RB_0LG1LF_0LC0LA_---0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6662_08 : ~halts (TM_from_str "1RB1RC_0LB0RC_1LD0LD_0RA1LE_1LA0LF_0LG1RC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RB0LC_1RD0RD_0LA1RE_1RA0RF_0RG1LC_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6662_09 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_0LE1RG_0RG1LF_0LE1LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_0RE1LG_0LG1RF_0RE1RF_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6662_10 : ~halts (TM_from_str "1RB1RC_0RC0RG_0LD1RE_1LC0RE_0LG0RF_1LE---_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_0RD1LE_1RC0LE_0RG0LF_1RE---_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6662_11 : ~halts (TM_from_str "1RB1RC_1LA0LD_0RF1LD_1LA0RE_1RA0LF_1LB0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RD_0LF1RD_1RA0LE_1LA0RF_1RB0LG_1RA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6662_12 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RG0LD_1RA1LE_1LA0LE_---0RD_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_0LG0RD_1LA1RE_1RA0RE_---0LD_1RB0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6662_13 : ~halts (TM_from_str "1RB1RD_0RC0LD_0LD1RG_1RE0LF_1LD0RB_0RA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RD_0RD1LG_1LE0RF_1RD0LB_0LA0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6662_14 : ~halts (TM_from_str "1RB1RD_0RC0RD_1LA0LE_1LC1RA_1LG1LF_---0LC_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LD_1RA0RE_1RC1LA_1RG1RF_---0RC_1RA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6662_15 : ~halts (TM_from_str "1RB1RE_0LC0LG_0RD1LB_1RA---_0RF0LC_1LB0RD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RG_0LD1RB_1LA---_0LF0RC_1RB0LD_1RA0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6662_16 : ~halts (TM_from_str "1RB1RE_0RC0LC_1LD1RA_0LA1LE_1LF0RB_1LG1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RC_1RD1LA_0RA1RE_1RF0LB_1RG1RD_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6662_17 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD1LF_1RA1LD_0RG1RB_1RC0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD1RF_1LA1RD_0LG1LB_1LC0RC_---0LD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6662_18 : ~halts (TM_from_str "1RB1RE_1LC1LA_0RA0LD_0LB0LC_0RA1RF_1RG---_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_0LA0RD_0RB0RC_0LA1LF_1LG---_0LC0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6662_19 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD0RF_1RC0LE_1RB0LD_1RG---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD0LF_1LC0RE_1LB0RD_1LG---_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6662_20 : ~halts (TM_from_str "1RB1RF_0LC1RE_1LD1LC_0RB0LC_1RF1RE_0RG0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LE_1RD1RC_0LB0RC_1LF1LE_0LG0LA_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6662_21 : ~halts (TM_from_str "1RB1RF_1RC0LD_0RD1RG_0LE0LA_1RF---_1LF0LG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_0LD1LG_0RE0RA_1LF---_1RF0RG_0LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6662_22 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1LE_1RC1LD_1RA0LF_0LE0RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1RE_1LC1RD_1LA0RF_0RE0LE_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6662_23 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD1RD_1LB0RA_1LF0LC_0RD0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD1LD_1RB0LA_1RF0RC_0LD0RB_0RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6662_24 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RB0RD_1RE0LE_1LD1LF_0RD0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LB0LD_1LE0RE_1RD1RF_0LD0LA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
