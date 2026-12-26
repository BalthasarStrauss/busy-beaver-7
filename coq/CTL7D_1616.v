(* CTL7D_1616.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1616) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1616_00 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LE1LD_0LC0LB_1RF0LE_0RA---_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0RE1RD_0RC0RB_1LF0RE_0LA---_1RF0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1616_01 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LG0LD_0RE0LC_0RF---_0LA1RA_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0RG0RD_0LE0RC_0LF---_0RA1LA_1RF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1616_02 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_0LB0LD_1RF---_0RC0LB_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_0RB0RD_1LF---_0LC0RB_0RD1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1616_03 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_0LB0LD_1RF---_0RC0LB_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_0RB0RD_1LF---_0LC0RB_1RF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1616_04 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_0LB1LA_1RF---_0RC0LB_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_0RB1RA_1LF---_0LC0RB_1RF1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1616_05 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_0LB1LE_1RF---_0RC0LB_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_0RB1RE_1LF---_0LC0RB_0RD0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1616_06 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_0LB1LF_1RF---_0RC0LD_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_0RB1RF_1LF---_0LC0RD_0RD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1616_07 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_0LB1LF_1RF---_0RC0LD_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_0RB1RF_1LF---_0LC0RD_1RF0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1616_08 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_1LB0LD_0RD1RF_0RC---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_1RB0RD_0LD1LF_0LC---_0RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1616_09 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_1LB0LD_1RB1RF_0RC---_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_1RB0RD_1LB1LF_0LC---_1LD1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1616_10 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_1LB0RA_1RA0LF_---1LE_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_1RB0LA_1LA0RF_---1RE_1LC0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1616_11 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_1LB1LD_---1RF_1LA0RC_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_1RB1RD_---1LF_1RA0LC_0RC1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1616_12 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_1LB1LD_---1RF_1RF0RC_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_1RB1RD_---1LF_1LF0LC_0RC1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1616_13 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA1LD_0LB1RG_1RF---_0RD0RC_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA1RD_0RB1LG_1LF---_0LD0LC_1RF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1616_14 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RE0LD_0RB0LF_0LF1RD_0LD1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LE0RD_0LB0RF_0RF1LD_0RD1RE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1616_15 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RE0RD_0LB1LD_1LB1RF_0RA---_0LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LE0LD_0RB1RD_1RB1LF_0LA---_0RG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1616_16 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RF1LD_0RD1LE_0LB0LD_1RA1RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LF1RD_0LD1RE_0RB0RD_1LA1LF_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1616_17 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RF1LD_0RD1LE_0LB0LD_1RA1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LF1RD_0LD1RE_0RB0RD_1LA1LF_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1616_18 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LD0LB_1RA0LA_0RF0RC_0RA0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1RD0RB_1LA0RA_0LF0LC_0LA0LC_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1616_19 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LD0LC_1RA0RF_0RC0LD_1LB1RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1RD0RC_1LA0LF_0LC0RD_1RB1LA_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1616_20 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE1LD_1LE0LF_1LF0RA_1RC0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1RE1RD_1RE0RF_1RF0LA_1LC0RE_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1616_21 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LF0LD_1LE1RC_1RA0RF_1RA0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1RF0RD_1RE1LC_1LA0LF_1LA0RC_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1616_22 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LF1LD_1LE---_1LB0RE_1RB0LB_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1RF1RD_1RE---_1RB0LE_1LB0RB_0RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1616_23 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LF1LD_1RA0LB_---1RF_1RB0RD_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1RF1RD_1LA0RB_---1LF_1LB0LD_1RB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1616_24 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LF1LD_1RC0RE_0RA0LC_1RF0LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1RF1RD_1LC0LE_0LA0RC_1LF0RB_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
