(* CTL7D_406.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 406) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_406_00 : ~halts (TM_from_str "1RB0LF_1LC0LG_1RD0LB_0RE0RC_1LF0LC_1LA1LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RG_1LD0RB_0LE0LC_1RF0RC_1RA1RE_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_406_01 : ~halts (TM_from_str "1RB0LF_1LC0RA_---0RD_1RF1LE_1LF1LA_1RG1LE_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_---0LD_1LF1RE_1RF1RA_1LG1RE_1LA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_406_02 : ~halts (TM_from_str "1RB0LF_1LC0RA_0LD0LC_1RE0RB_1RD1RB_1LG---_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0RD0RC_1LE0LB_1LD1LB_1RG---_0RE1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_406_03 : ~halts (TM_from_str "1RB0LF_1LC0RA_0LD1LC_0LE1LC_1LF1LG_1RG---_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0RD1RC_0RE1RC_1RF1RG_1LG---_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_406_04 : ~halts (TM_from_str "1RB0LF_1LC0RA_0LE1RD_1LC0RD_1LA1LE_1RA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0RE1LD_1RC0LD_1RA1RE_1LA0RG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_406_05 : ~halts (TM_from_str "1RB0LF_1LC0RA_0LG1LD_1LE0LB_1LA0LC_0RG---_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0RG1RD_1RE0RB_1RA0RC_0LG---_0LE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_406_06 : ~halts (TM_from_str "1RB0LF_1LC0RA_0LG1RD_1LE1LD_1LA0LB_0RG1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0RG1LD_1RE1RD_1RA0RB_0LG1RE_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_406_07 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RE0LD_1RC---_1LB1RF_1LA0RG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0LE0RD_1LC---_1RB1LF_1RA0LG_0RE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_406_08 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LA0RD_1LF1RE_0RB0RG_1LA0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RA0LD_1RF1LE_0LB0LG_1RA0RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_406_09 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LD0RD_---1LE_1LF0LE_1RG1LC_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RD0LD_---1RE_1RF0RE_1LG1RC_0LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_406_10 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LE0LD_1LE1LC_1RA1LB_0RE1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RE0RD_1RE1RC_1LA1RB_0LE1RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_406_11 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LE0LD_1LE1LD_1RA1LB_0RE1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RE0RD_1RE1RD_1LA1RB_0LE1RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_406_12 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LF0RD_0RF1RE_0RC0RG_1LA0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RF0LD_0LF1LE_0LC0LG_1RA0RC_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_406_13 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LG1LD_1LE0LF_1LF1RE_1LA1LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RG1RD_1RE0RF_1RF1LE_1RA1RC_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_406_14 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RD0LB_0LD1RE_0RF---_1LG1RG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LD0RB_0RD1LE_0LF---_1RG1LG_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_406_15 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RD1RC_1LE0RG_1LG0LF_1LA0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LD1LC_1RE0LG_1RG0RF_1RA0RA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_406_16 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RD1RC_1RE0LB_1LB0RG_1LA0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LD1LC_1LE0RB_1RB0LG_1RA0RA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_406_17 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RE1LD_0LE1LG_1LA1LB_0RG1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LE1RD_0RE1RG_1RA1RB_0LG1RE_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_406_18 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RF1LD_1RE0LC_1LC1RE_1LA1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LF1RD_1LE0RC_1RC1LE_1RA1RG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_406_19 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_0LC1LD_1RA1RB_0RA1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_0RC1RD_1LA1LB_0LA1RG_1RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_406_20 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RF0LD_1LE---_0LC0RC_1LG1RB_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0LF0RD_1RE---_0RC0LC_1RG1LB_1RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_406_21 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LG0RD_1RA0LE_1RF---_1RC1LF_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RG0LD_1LA0RE_1LF---_1LC1RF_0RE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_406_22 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE0LD_1LE1LC_0RE1RA_---1LG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LE0RD_1RE1RC_0LE1LA_---1RG_1LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_406_23 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE1LD_0LC1LG_1LA0RA_1LA0RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LE1RD_0RC1RG_1RA0LA_1RA0LF_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_406_24 : ~halts (TM_from_str "1RB0LF_1LC0RC_---1LD_1LE1RE_1RD0RA_1LG0LD_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_---1RD_1RE1LE_1LD0LA_1RG0RD_0LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
