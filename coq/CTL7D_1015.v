(* CTL7D_1015.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1015) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1015_00 : ~halts (TM_from_str "1RB1LD_1RC---_0RD1RD_0RE0LF_1LE0LA_1LG1LA_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0LD1LD_0LE0RF_1RE0RA_1RG1RA_0RC0RD") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1015_01 : ~halts (TM_from_str "1RB1LD_1RC---_0RD1RE_1RE0RG_1LF1LE_1LC0LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0LD1LE_1LE0LG_1RF1RE_1RC0RF_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1015_02 : ~halts (TM_from_str "1RB1LD_1RC---_1LA0RE_0LG1LE_1RF0LA_1RC1RF_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA0LE_0RG1RE_1LF0RA_1LC1LF_1RB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1015_03 : ~halts (TM_from_str "1RB1LD_1RC---_1LA0RE_0RD0LA_0LE0RF_1RG0LA_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA0LE_0LD0RA_0RE0LF_1LG0RA_1LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1015_04 : ~halts (TM_from_str "1RB1LD_1RC---_1LA1RC_0LG1LE_1LF0LA_0RC1RF_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA1LC_0RG1RE_1RF0RA_0LC1LF_1LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1015_05 : ~halts (TM_from_str "1RB1LD_1RC---_1LA1RD_1LE0LA_1RF1LE_0RA1RG_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA1LD_1RE0RA_1LF1RE_0LA1LG_0LF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1015_06 : ~halts (TM_from_str "1RB1LD_1RC---_1LD0RC_1LG0RE_1RA1RF_0RC1RD_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RD0LC_1RG0LE_1LA1LF_0LC1LD_1RE0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1015_07 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1LC_1RE0LD_1LC0RF_1RG0LG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RD1RC_1LE0RD_1RC0LF_1LG0RG_1LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1015_08 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RC_1LG0LE_1LA0RF_1RE1RE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RD1LC_1RG0RE_1RA0LF_1LE1LE_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1015_09 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0RB_0LA1LE_0LD1RF_1RG0RE_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1LD0LB_0RA1RE_0RD1LF_1LG0LE_0RF1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1015_10 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0RF_0LE0LA_1RG1LA_1LE0RD_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1LD0LF_0RE0RA_1LG1RA_1RE0LD_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1015_11 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LA0RC_1LB0LE_1LB0LF_---0LG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_0RA0LC_1RB0RE_1RB0RF_---0RG_1RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1015_12 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LA0RC_1LB0LE_1LB0LF_---1LG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_0RA0LC_1RB0RE_1RB0RF_---1RG_1LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1015_13 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LA0RC_1RF0LE_1LB0LF_---1LG_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_0RA0LC_1LF0RE_1RB0RF_---1RG_1LB1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1015_14 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD1RC_1RE0LG_1RF0RA_1LD---_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD1LC_1LE0RG_1LF0LA_1RD---_1RB1RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1015_15 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA0RF_1LE1LA_1LB0RD_1RG1RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1RA0LF_1RE1RA_1RB0LD_1LG1LC_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1015_16 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA0RG_1RF0LE_1LA1LE_1LB0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1RA0LG_1LF0RE_1RA1RE_1RB0LA_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1015_17 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA1RE_1LF0RE_0RG1LB_0RD0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1RA1LE_1RF0LE_0LG1RB_0LD0RE_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1015_18 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA1RE_1LF1RC_0RD1LB_0LG0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1RA1LE_1RF1LC_0LD1RB_0RG0RE_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1015_19 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA1RE_1LF1RC_0RG1LB_0RD0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1RA1LE_1RF1LC_0LG1RB_0LD0RE_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1015_20 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LB1RE_1RC1LG_1RE0RF_0LB1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1RB1LE_1LC1RG_1LE0LF_0RB1LF_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1015_21 : ~halts (TM_from_str "1RB1LD_1RC0LA_1RD1RG_1RE1LA_0LA0RF_1RB0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1LD1LG_1LE1RA_0RA0LF_1LB0RD_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1015_22 : ~halts (TM_from_str "1RB1LD_1RC0LB_0LA0RF_0RE1LA_0RC1RA_1RG0RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_0RA0LF_0LE1RA_0LC1LA_1LG0LB_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1015_23 : ~halts (TM_from_str "1RB1LD_1RC0LB_0LD0RF_---1LE_0LA1LA_0RG1LB_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_0RD0LF_---1RE_0RA1RA_0LG1RB_0RB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1015_24 : ~halts (TM_from_str "1RB1LD_1RC0LB_1LA0RG_1RE1RB_1LG1RF_0RE0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_1RA0LG_1LE1LB_1RG1LF_0LE0LA_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
