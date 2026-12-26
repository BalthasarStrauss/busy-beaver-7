(* CTL7D_1288.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1288) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1288_00 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LA0LD_1LE1LF_0RF1RF_1RB0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RA0RD_1RE1RF_0LF1LF_1LB0RB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1288_01 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RA0LD_1LE1LF_0LC0LB_1LD---_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1LA0RD_1RE1RF_0RC0RB_1RD---_0LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1288_02 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RD0LC_1RE---_0RG1RF_1RB1LA_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1LD0RC_1LE---_0LG1LF_1LB1RA_0RB1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1288_03 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RD1LB_0LA0RE_1LD0RF_1LC0RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1LD1RB_0RA0LE_1RD0LF_1RC0LC_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1288_04 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RE0LD_0LB1RB_1RG1RF_1RC0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1LE0RD_0RB1LB_1LG1LF_1LC0LE_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1288_05 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LA_0LE0LD_0RF1LA_1RF1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_0RD1RA_0RE0RD_0LF1RA_1LF1LB_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1288_06 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LB_1RA1LE_---0LF_0LA0LG_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_0RD1RB_1LA1RE_---0RF_0RA0RG_1RC1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1288_07 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LF1LD_1LE0RD_1LA---_0LC1RG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_0RF1RD_1RE0LD_1RA---_0RC1LG_1LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1288_08 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1RB_0LF1RE_0LE0LD_1RF1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1RD1LB_0RF1LE_0RE0RD_1LF1RA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1288_09 : ~halts (TM_from_str "1RB1LG_1LC0RB_1RE1LD_1LA1RF_---1RB_0RG0LC_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1LE1RD_1RA1LF_---1LB_0LG0RC_1RF0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1288_10 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LA0RD_0LF1RE_0LF0RB_1RA1LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_0RA0LD_0RF1LE_0RF0LB_1LA1RB_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1288_11 : ~halts (TM_from_str "1RB1LG_1LC0RC_0RA0LD_0LE0RG_1LF0RD_0LC0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_0LA0RD_0RE0LG_1RF0LD_0RC0RE_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1288_12 : ~halts (TM_from_str "1RB1LG_1LC0RC_0RD1LA_0LE0RF_1LF---_1LA0LG_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_0LD1RA_0RE0LF_1RF---_1RA0RG_1RE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1288_13 : ~halts (TM_from_str "1RB1LG_1LC0RC_0RD1RC_1RE0LG_1RF0RG_1RG---_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_0LD1LC_1LE0RG_1LF0LG_1LG---_1RD1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1288_14 : ~halts (TM_from_str "1RB1LG_1LC0RC_1LA1RD_1RB1LE_0LF1LD_1RA0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1RA1LD_1LB1RE_0RF1RD_1LA0RA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1288_15 : ~halts (TM_from_str "1RB1LG_1LC0RC_1LA1RD_1RB1LE_0LF1LD_1RD0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1RA1LD_1LB1RE_0RF1RD_1LD0RA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1288_16 : ~halts (TM_from_str "1RB1LG_1LC0RC_1LD1RD_1RB1LE_0LF1LD_1RD0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1RD1LD_1LB1RE_0RF1RD_1LD0RA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1288_17 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RB1RD_1RB1LE_0LF1LD_0LC0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LB1LD_1LB1RE_0RF1RD_0RC0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1288_18 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RB1RD_1RB1LE_0LF1LD_1RD0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LB1LD_1LB1RE_0RF1RD_1LD0RA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1288_19 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RD0LD_1RE0RA_0LF---_1LG1LF_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LD0RD_1LE0LA_0RF---_1RG1RF_0RB0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1288_20 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1RE0LA_---1RF_1LA1RB_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1LE0RA_---1LF_1RA1LB_0RB0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1288_21 : ~halts (TM_from_str "1RB1LG_1LC0RD_---0LD_1RE0LE_1RF1LC_1LA0LB_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_---0RD_1LE0RE_1LF1RC_1RA0RB_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1288_22 : ~halts (TM_from_str "1RB1LG_1LC0RD_---0LD_1RE0LE_1RF1LC_1LA0LB_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_---0RD_1LE0RE_1LF1RC_1RA0RB_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1288_23 : ~halts (TM_from_str "1RB1LG_1LC0RD_0LD0LC_0RE0LB_1RF1RA_0RA0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_0RD0RC_0LE0RB_1LF1LA_0LA0LD_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1288_24 : ~halts (TM_from_str "1RB1LG_1LC0RD_0LE1RB_1LC0RA_1LF1LC_0LA1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_0RE1LB_1RC0LA_1RF1RC_0RA1RB_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
