(* CTL7D_1327.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1327) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1327_00 : ~halts (TM_from_str "1RB0LE_1RC0LE_1RD1RF_0RE---_1LB0LC_1LG0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_1LD1LF_0LE---_1RB0RC_1RG0LA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1327_01 : ~halts (TM_from_str "1RB0LE_1RC0LF_0RD0RG_1LE0LG_1RF1LD_---1LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_0LD0LG_1RE0RG_1LF1RD_---1RG_1LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1327_02 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RF_1LA0LA_1RA0LA_0RD0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_1RD0LF_1RA0RA_1LA0RA_0LD0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1327_03 : ~halts (TM_from_str "1RB0LE_1RC0LG_1RD0LB_1LA1RF_0LA1LA_0RA0LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RG_1LD0RB_1RA1LF_0RA1RA_0LA0RB_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1327_04 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD---_1LE1RD_1LA1LF_1RG1RA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD---_1RE1LD_1RA1RF_1LG1LA_1RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1327_05 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RC_1LE1LD_1LA0LF_1LD0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LC_1RE1RD_1RA0RF_1RD0RG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1327_06 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RF_---0LA_1LA1LC_1RG0LA_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LF_---0RA_1RA1RC_1LG0RA_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1327_07 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RD_1LA0RG_0LA0LF_1RF1LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LD_1RA0LG_0RA0RF_1LF1RE_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1327_08 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RC_1LA1RG_1LA0LF_1RF1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LC_1RA1LG_1RA0RF_1LF1RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1327_09 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RG_1RE---_1LA1LF_1LE0LA_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LG_1LE---_1RA1RF_1RE0RA_1LA1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1327_10 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD1RG_0RE---_1LE1LF_1LA1RA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_0LD1LG_0LE---_1RE1RF_1RA1LA_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1327_11 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD1RG_1RB1LA_1LA0LF_1LE0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD1LG_1LB1RA_1RA0RF_1RE0RE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1327_12 : ~halts (TM_from_str "1RB0LE_1RC0RE_0RD---_1RE0LF_1LA1RC_0LG0RA_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_0LD---_1LE0RF_1RA1LC_0RG0LA_0RE1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1327_13 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD0RG_1LE0RD_1LA0LD_1RA0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD0LG_1RE0LD_1RA0RD_1LA0LE_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1327_14 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RC_1LA1RG_1LA0LA_1LG1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LC_1RA1LG_1RA0RA_1RG1LB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1327_15 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD1RB_1LE1RD_1RF0LF_1LA0RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0RD1LB_1RE1LD_1LF0RF_1RA0LC_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1327_16 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RB_1LE1RF_1LA0LE_0RB1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RB_1LD0LB_1RE1LF_1RA0RE_0LB1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1327_17 : ~halts (TM_from_str "1RB0LE_1RC1LD_1LD0RF_0LE1LD_1LB0RA_0LD1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1RD0LF_0RE1RD_1RB0LA_0RD1LG_---0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1327_18 : ~halts (TM_from_str "1RB0LE_1RC1LE_0LC1RD_1LD0RA_1RF0LA_1RG---_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_0RC1LD_1RD0LA_1LF0RA_1LG---_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1327_19 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD1LC_1LE0RG_---0LB_1LC0LA_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_1LD1RC_1RE0LG_---0RB_1RC0RA_0RB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1327_20 : ~halts (TM_from_str "1RB0LE_1RC1RB_0LD0LA_1RE0RD_0LF0LG_1LA1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_0RD0RA_1LE0LD_0RF0RG_1RA1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1327_21 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RG_1LA0LA_1RF0LA_0LG---_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LG_1RA0RA_1LF0RA_0RG---_0LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1327_22 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0LB_1LE1LE_1LA0LD_0LF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0RB_1RE1RE_1RA0RD_0RF1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1327_23 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0LF_1LE1LE_1LA0LD_1RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0RF_1RE1RE_1RA0RD_1LA1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1327_24 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RA_1LE1LE_1LA0LD_1RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LA_1RE1RE_1RA0RD_1LA1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
