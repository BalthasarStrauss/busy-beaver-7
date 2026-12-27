(* CTL7D_4433.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4433) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4433_00 : ~halts (TM_from_str "1RB---_0LC0RF_0RD0LC_1LE0LG_1LA0LG_0RF1RD_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LD0RC_1RE0RG_1RA0RG_0LF1LD_1RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4433_01 : ~halts (TM_from_str "1RB---_1LC0LC_1RA1LD_1LE0LD_0RF1RG_1RF0LE_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LA1RD_1RE0RD_0LF1LG_1LF0RE_0LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4433_02 : ~halts (TM_from_str "1RB---_1LC0LD_1LF0LD_1LA1RE_0RE0LF_0RG1LD_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1RF0RD_1RA1LE_0LE0RF_0LG1RD_0LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4433_03 : ~halts (TM_from_str "1RB---_1LC0LE_0LF1RD_1RF0LB_0RF0LA_1LD0RG_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RF1LD_1LF0RB_0LF0RA_1RD0LG_0LB0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4433_04 : ~halts (TM_from_str "1RB---_1LC0LG_0LC1RD_1LE0RB_0RF0LE_1LG0RD_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0RC1LD_1RE0LB_0LF0RE_1RG0LD_1RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4433_05 : ~halts (TM_from_str "1RB---_1LC0RE_1LA1LD_1LC0LD_0RE0RF_1LG0LC_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RA1RD_1RC0RD_0LE0LF_1RG0RC_0RG1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4433_06 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0LF_1RF1LE_0LA0LE_0LB1RG_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0RF_1LF1RE_0RA0RE_0RB1LG_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4433_07 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RF_1LG0LE_0RC1LA_0RD1LG_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LF_1RG0RE_0LC1RA_0LD1RG_0RC1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4433_08 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RA_1LA0RE_1LB1LF_0RG0LB_1RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD1LA_1RA0LE_1RB1RF_0LG0RB_1LG0RF") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4433_09 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RB_0LE1RF_1RF1LA_1LF1LG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0LB_0RE1LF_1LF1RA_1RF1RG_1LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4433_10 : ~halts (TM_from_str "1RB0LA_1LC0LC_0LD0LC_1RE---_0RE0RF_1LG1LA_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RC_0RD0RC_1LE---_0LE0LF_1RG1RA_0RG1LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4433_11 : ~halts (TM_from_str "1RB0LA_1LC0LG_0RE0LD_1RC---_0RE1RF_1LG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0LE0RD_1LC---_0LE1LF_1RG0RC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4433_12 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LA1LD_1RE---_0RF0RF_0RF0RB_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RA1RD_1LE---_0LF0LF_0LF0LB_0RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4433_13 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0LE_1LE0LD_1RC1LA_1RG---_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0RE_1RE0RD_1LC1RA_1LG---_0RB1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4433_14 : ~halts (TM_from_str "1RB0LA_1RC1LA_1RD0LB_1RE1RF_1LC0LD_0RF1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RA_1LD0RB_1LE1LF_1RC0RD_0LF1LG_1LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4433_15 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD0LD_1LA1RG_0RF0RA_0RC1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RD0RD_1RA1LG_0LF0LA_0LC1LF_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4433_16 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RE_1LA1LG_0RF1RB_---0LB_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LE_1RA1RG_0LF1LB_---0RB_0RC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4433_17 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LG1RD_1RE1LA_1LD---_0RF0RC_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_1RG1LD_1LE1RA_1RD---_0LF0LC_0RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4433_18 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RF_1RE1LE_0LA0LE_0LG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RA0LF_1LE1RE_0RA0RE_0RG---_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4433_19 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_0RD1RC_0LF---_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_0LD1LC_0RF---_0RF1RG_0RA0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4433_20 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA1LB_1LA0RD_1LD1LF_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA1RB_1RA0LD_1RD1RF_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4433_21 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD1RG_0LD1LA_0RE0RC_1RC0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD1LG_0RD1RA_0LE0LC_1LC0RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4433_22 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LF1LA_0RD1RE_0RB---_0LA0RG_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RF1RA_0LD1LE_0LB---_0RA0LG_0RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4433_23 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RE1LD_1RE---_1LA0RB_0LF1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LE1RD_1LE---_1RA0LB_0RF1RG_0RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4433_24 : ~halts (TM_from_str "1RB0LG_0LC1LG_1LC0LD_0LE1LD_1RF---_1RA0RF_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RG_1RC0RD_0RE1RD_1LF---_1LA0LF_0LF0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
