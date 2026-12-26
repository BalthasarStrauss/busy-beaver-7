(* CTL7D_1698.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1698) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1698_00 : ~halts (TM_from_str "1RB0LF_1LB1RC_---0RD_0RE0LA_1LE1LA_1LG0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1LC_---0LD_0LE0RA_1RE1RA_1RG0RG_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1698_01 : ~halts (TM_from_str "1RB0LF_1LC---_1LG0LD_1LE0RF_1RC1LA_1RE0LE_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1RG0RD_1RE0LF_1LC1RA_1LE0RE_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1698_02 : ~halts (TM_from_str "1RB0LF_1LC0LD_0LE1LD_0RB0RE_1RA0LA_0LG0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_0RE1RD_0LB0LE_1LA0RA_0RG0LB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1698_03 : ~halts (TM_from_str "1RB0LF_1LC0LD_1RD1LA_---1RE_0RF1RE_1LB0LG_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_1LD1RA_---1LE_0LF1LE_1RB0RG_0LE1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1698_04 : ~halts (TM_from_str "1RB0LF_1LC0LF_---1LD_1LE1LD_0RF1LG_0RA1RF_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RF_---1RD_1RE1RD_0LF1RG_0LA1LF_0RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1698_05 : ~halts (TM_from_str "1RB0LF_1LC0LG_1RD0LB_0RE0RC_1RF1LC_1LE1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RG_1LD0RB_0LE0LC_1LF1RC_1RE1RE_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1698_06 : ~halts (TM_from_str "1RB0LF_1LC0LG_1RD0LC_0RE1RA_0RB0LC_1LD1LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RG_1LD0RC_0LE1LA_0LB0RC_1RD1RF_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1698_07 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LF0RD_1LC1RE_0RC0RG_1LA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RF0LD_1RC1LE_0LC0LG_1RA0RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1698_08 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LF1LD_0LE---_0RB1RG_1LA1LB_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RF1RD_0RE---_0LB1LG_1RA1RB_1LE1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1698_09 : ~halts (TM_from_str "1RB0LF_1LC0RC_---1RD_1LE0RD_1LF0RA_1RG0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_---1LD_1RE0LD_1RF0LA_1LG0RG_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1698_10 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RD1LA_1RE1RB_1RA---_0LG0LA_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LD1RA_1LE1LB_1LA---_0RG0RA_1LE1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1698_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE0RB_0RB1LA_0RF---_1LG0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RE0LB_0LB1RA_0LF---_1RG0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1698_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_1RG1RE_1LC0RA_0LC0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_1LG1LE_1RC0LA_0RC0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1698_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_---1LD_1LA0LB_1RA1RE_1LA1LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---1RD_1RA0RB_1LA1LE_1RA1RG_0RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1698_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA0LD_1LA---_1LD0RG_0LE0RB_1LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RA0RD_1RA---_1RD0LG_0RE0LB_1RG1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1698_15 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LE1LD_0LC1LE_1RF1RB_1RB1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RE1RD_0RC1RE_1LF1LB_1LB1RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1698_16 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_0LB0RB_0LD1RE_1LG1LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_0RB0LB_0RD1LE_1RG1RC_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1698_17 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1LA---_0RB1LA_1LG0LE_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RB_1RA---_0LB1RA_1RG0RE_1RE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1698_18 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG1LD_1LE0LA_1RB0RA_1LG---_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG1RD_1RE0RA_1LB0LA_1RG---_0RC1LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1698_19 : ~halts (TM_from_str "1RB0LF_1LC0RG_---0LD_0RE1LE_1LF0LC_1LA0LG_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_---0RD_0LE1RE_1RF0RC_1RA0RG_1LB1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1698_20 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RD0LB_1RE1RD_1LA0RC_---1LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RB_1LD0RB_1LE1LD_1RA0LC_---1RG_0RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1698_21 : ~halts (TM_from_str "1RB0LF_1LC1RA_0LD0LC_1LE0LG_1RF---_1LG1RE_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0RD0RC_1RE0RG_1LF---_1RG1LE_0RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1698_22 : ~halts (TM_from_str "1RB0LF_1LC1RD_---1LA_1LB0RE_1LB1RE_1LG0LC_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_---1RA_1RB0LE_1RB1LE_1RG0RC_1LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1698_23 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LE1LA_1RA0RB_---1LB_0LG0LF_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RE1RA_1LA0LB_---1RB_0RG0RF_1LG1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1698_24 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LD0LC_1RD0RE_1RA0RA_0LG---_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RD0RC_1LD0LE_1LA0LA_0RG---_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
