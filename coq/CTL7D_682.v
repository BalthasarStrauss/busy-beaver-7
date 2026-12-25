(* CTL7D_682.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 682) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_682_00 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD0LB_1RF0LA_1LC1RE_---1LG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RD0RB_1LF0RA_1RC1LE_---1RG_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_682_01 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD0LB_1RF0LA_1LC1RE_---1RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RD0RB_1LF0RA_1RC1LE_---1LG_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_682_02 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD0LC_1RE1LB_1RC1RF_1RG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RD0RC_1LE1RB_1LC1LF_1LG0LA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_682_03 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD0RF_0LA1LE_1RG0LC_0RE---_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RD0LF_0RA1RE_1LG0RC_0LE---_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_682_04 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD1RG_1RA0LE_1RD0LF_1RG1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RD1LG_1LA0RE_1LD0RF_1LG1RE_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_682_05 : ~halts (TM_from_str "1RB0RE_1RC0LD_1RD0RD_1LE0RG_1RA0LF_1LB1LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1LD0LD_1RE0LG_1LA0RF_1RB1RB_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_682_06 : ~halts (TM_from_str "1RB0RE_1RC0LD_1RD0RD_1LE1RG_1RA0LF_1LB1LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1LD0LD_1RE1LG_1LA0RF_1RB1RB_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_682_07 : ~halts (TM_from_str "1RB0RE_1RC0LD_1RD0RD_1LE1RG_1RA0LF_1LB1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1LD0LD_1RE1LG_1LA0RF_1RB1RB_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_682_08 : ~halts (TM_from_str "1RB0RE_1RC0LD_1RD0RG_1LE0RD_1RA0LF_1LB1LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1LD0LG_1RE0LD_1LA0RF_1RB1RB_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_682_09 : ~halts (TM_from_str "1RB0RE_1RC0LD_1RD0RG_1LE0RD_1RA0LF_1LB1LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1LD0LG_1RE0LD_1LA0RF_1RB1RB_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_682_10 : ~halts (TM_from_str "1RB0RE_1RC0LD_1RD0RG_1LE0RG_1RA0LF_1LB1LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1LD0LG_1RE0LG_1LA0RF_1RB1RB_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_682_11 : ~halts (TM_from_str "1RB0RE_1RC0LD_1RD1RG_1LE0RD_1RA0LF_1LB1LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1LD1LG_1RE0LD_1LA0RF_1RB1RB_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_682_12 : ~halts (TM_from_str "1RB0RE_1RC0LD_1RD1RG_1LE0RD_1RA0LF_1LB1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1LD1LG_1RE0LD_1LA0RF_1RB1RB_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_682_13 : ~halts (TM_from_str "1RB0RE_1RC0LD_1RD1RG_1LE1RG_1RA0LF_1LB1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1LD1LG_1RE1LG_1LA0RF_1RB1RB_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_682_14 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_1RF1LB_1RD0RG_1LE0LA_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_0RD---_1LF1RB_1LD0LG_1RE0RA_0RC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_682_15 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LD1RC_1RE0LE_1RF0LC_1RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1RD1LC_1LE0RE_1LF0RC_1LA0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_682_16 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD1RG_1LB0LF_1RE0LD_1LB1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1LD1LG_1RB0RF_1LE0RD_1RB1RA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_682_17 : ~halts (TM_from_str "1RB0RE_1RC0LF_0LD0RG_0LE1LD_0RF1RE_1RA0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_0RD0LG_0RE1RD_0LF1LE_1LA0RF_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_682_18 : ~halts (TM_from_str "1RB0RE_1RC0LF_0RD0RG_1LD1RE_1RA0LB_1LE0LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_0LD0LG_1RD1LE_1LA0RB_1RE0RB_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_682_19 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LC1RD_1RG1LE_1RA0RF_1LD1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1RC1LD_1LG1RE_1LA0LF_1RD1RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_682_20 : ~halts (TM_from_str "1RB0RE_1RC0LF_1RD---_0LE1RG_1LF1LF_0LB1LE_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1LD---_0RE1LG_1RF1RF_0RB1RE_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_682_21 : ~halts (TM_from_str "1RB0RE_1RC0LF_1RD0LE_1LE1RA_1RG1LC_---1LE_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1LD0RE_1RE1LA_1LG1RC_---1RE_0RD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_682_22 : ~halts (TM_from_str "1RB0RE_1RC0LF_1RD0RA_1LE1RF_1LB1LE_1LG0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1LD0LA_1RE1LF_1RB1RE_1RG0RE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_682_23 : ~halts (TM_from_str "1RB0RE_1RC0LF_1RD1RG_1LE1RA_---1LF_1LA1LB_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1LD1LG_1RE1LA_---1RF_1RA1RB_0LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_682_24 : ~halts (TM_from_str "1RB0RE_1RC0LG_0RD1LE_1LB1RE_1RA1RF_---1LG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_0LD1RE_1RB1LE_1LA1LF_---1RG_1RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
