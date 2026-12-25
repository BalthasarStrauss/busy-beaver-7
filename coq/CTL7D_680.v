(* CTL7D_680.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 680) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_680_00 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1LE0LE_1RF0LE_0RA1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1RE0RE_1LF0RE_0LA1RD_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_680_01 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1LE0LE_1RF0LE_0RA1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1RE0RE_1LF0RE_0LA1RE_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_680_02 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA0LD_0LB0RF_0LA0RD_1LB1RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LA0RD_0RB0LF_0RA0LD_1RB1LA_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_680_03 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA0LD_0LB0RF_0LA0RD_1LB1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LA0RD_0RB0LF_0RA0LD_1RB1LA_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_680_04 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA0LD_1LB1LC_1RF0RC_1RC0RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LA0RD_1RB1RC_1LF0LC_1LC0LD_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_680_05 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA1LD_1LE1LC_1RF0LB_1RA1RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LA1RD_1RE1RC_1LF0RB_1LA1LF_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_680_06 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RB0LD_0RE0LC_0LF---_1RA1RB_0RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LB0RD_0LE0RC_0RF---_1LA1LB_0LF0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_680_07 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RB0LD_0RE0LC_0LF---_1RA1RB_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LB0RD_0LE0RC_0RF---_1LA1LB_1RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_680_08 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RB1LD_1LE0LC_0RF0LG_---0LG_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LB1RD_1RE0RC_0LF0RG_---0RG_1LA1LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_680_09 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RD0LB_0RF0LA_1RE0RC_0LA1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LD0RB_0LF0RA_1LE0LC_0RA1LA_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_680_10 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RD0LC_0RA---_0LF0RE_1RA0LB_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LD0RC_0LA---_0RF0LE_1LA0RB_1RF0RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_680_11 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RE0LD_0RE0LC_0LF---_1RA1RB_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LE0RD_0LE0RC_0RF---_1LA1LB_1RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_680_12 : ~halts (TM_from_str "1RB0RE_1RC---_0LD0RA_1RG1LA_0LF1LE_1RD0LD_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD0LA_1LG1RA_0RF1RE_1LD0RD_1RE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_680_13 : ~halts (TM_from_str "1RB0RE_1RC---_0LD0RF_0LA0RC_1LD0LC_0RG1LG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD0LF_0RA0LC_1RD0RC_0LG1RG_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_680_14 : ~halts (TM_from_str "1RB0RE_1RC---_0LD0RF_1RG1LA_0LF1LE_1RD0LD_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD0LF_1LG1RA_0RF1RE_1LD0RD_1RE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_680_15 : ~halts (TM_from_str "1RB0RE_1RC---_0RD1LA_1LE1RB_0LF0RF_0LA0LG_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0LD1RA_1RE1LB_0RF0LF_0RA0RG_0RA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_680_16 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0LB_1RE0RA_0LF1LE_1RG0LG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD0RB_1LE0LA_0RF1RE_1LG0RG_0LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_680_17 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0LC_1RF1RE_1LG1RD_0LA0RA_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD0RC_1LF1LE_1RG1LD_0RA0LA_0RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_680_18 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0LC_1RF1RE_1LG1RD_0LA0RA_0RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD0RC_1LF1LE_1RG1LD_0RA0LA_0LG1RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_680_19 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0LD_1RE0LC_1RF0RD_1LC1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD0RD_1LE0RC_1LF0LD_1RC1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_680_20 : ~halts (TM_from_str "1RB0RE_1RC---_1RD---_1RE1LD_1RF1LE_1LG1RA_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD---_1LE1RD_1LF1RE_1RG1LA_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_680_21 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0RA_0RE1RC_1LF0RF_0LG1LE_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD0LA_0LE1LC_1RF0LF_0RG1RE_0LC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_680_22 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0RD_1RE1LE_1LC0LF_1LG1RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD0LD_1LE1RE_1RC0RF_1RG1LG_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_680_23 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0RF_1RE0LC_1RF1LE_1LG1RA_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD0LF_1LE0RC_1LF1RE_1RG1LA_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_680_24 : ~halts (TM_from_str "1RB0RE_1RC---_1RD1LF_1RE0LF_1LF0RG_0LA1LD_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD1RF_1LE0RF_1RF0LG_0RA1RD_1LA0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
