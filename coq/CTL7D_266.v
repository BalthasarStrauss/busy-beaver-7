(* CTL7D_266.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 266) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_266_00 : ~halts (TM_from_str "1RB0LC_1LC1LE_1LA0LD_1RE1LF_0RE1RF_1LG0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RE_1RA0RD_1LE1RF_0LE1LF_1RG0LA_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_266_01 : ~halts (TM_from_str "1RB0LC_1LC1LE_1LA0RD_0RF1RC_0RD0LA_1LG1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RE_1RA0LD_0LF1LC_0LD0RA_1RG1LG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_266_02 : ~halts (TM_from_str "1RB0LC_1LC1LE_1LA0RD_0RF1RC_1LB0LA_1LE0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RE_1RA0LD_0LF1LC_1RB0RA_1RE0LG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_266_03 : ~halts (TM_from_str "1RB0LC_1LC1LE_1LA0RD_0RF1RC_1LB0LA_1LE1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RE_1RA0LD_0LF1LC_1RB0RA_1RE1LG_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_266_04 : ~halts (TM_from_str "1RB0LC_1LC1LE_1LA0RD_0RF1RC_1LB0LA_1LE1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RE_1RA0LD_0LF1LC_1RB0RA_1RE1LG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_266_05 : ~halts (TM_from_str "1RB0LC_1LC1LE_1LA0RD_1RF1RC_---0LA_1LF0RG_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RE_1RA0LD_1LF1LC_---0RA_1RF0LG_1RB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_266_06 : ~halts (TM_from_str "1RB0LC_1LC1LE_1LA0RD_1RF1RC_1LC0LA_1LB0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RE_1RA0LD_1LF1LC_1RC0RA_1RB0LG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_266_07 : ~halts (TM_from_str "1RB0LC_1LC1LE_1RD0RA_0RE---_1LF1RC_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RE_1LD0LA_0LE---_1RF1LC_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_266_08 : ~halts (TM_from_str "1RB0LC_1LC1RA_0LF0LD_1LE1RE_0LC---_1RF0RG_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_0RF0RD_1RE1LE_0RC---_1LF0LG_0LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_266_09 : ~halts (TM_from_str "1RB0LC_1LC1RA_0LG1LD_1LA1LE_1LF1RE_0RE0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_0RG1RD_1RA1RE_1RF1LE_0LE0LB_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_266_10 : ~halts (TM_from_str "1RB0LC_1LC1RA_0LG1LD_1LA1LE_1LF1RE_0RE0RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_0RG1RD_1RA1RE_1RF1LE_0LE0LB_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_266_11 : ~halts (TM_from_str "1RB0LC_1LC1RA_1RD1LB_0RB0RE_0RF0LC_1RF0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_1LD1RB_0LB0LE_0LF0RC_1LF0LG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_266_12 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LE1RD_1LG0RB_0RG0LF_1LE0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0RE1LD_1RG0LB_0LG0RF_1RE0RA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_266_13 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD1LA_1RE1LF_0RB0RE_1LG0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1RD1RA_1LE1RF_0LB0LE_1RG0LD_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_266_14 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RD1LA_1LE1LG_1RF0LD_0LB0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1LD1RA_1RE1RG_1LF0RD_0RB0LE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_266_15 : ~halts (TM_from_str "1RB0LC_1LC1RD_---1LD_1LE0RG_0LF1LC_0LG0LF_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_---1RD_1RE0LG_0RF1RC_0RG0RF_1LA1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_266_16 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA0LB_0RB1RE_0RF0LB_1RG0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RA0RB_0LB1LE_0LF0RB_1LG0RB_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_266_17 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA0LB_0RB1RE_1LE0RF_0RG1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RA0RB_0LB1LE_1RE0LF_0LG1LA_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_266_18 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1LC_1RD0RE_0RG1RF_1LA1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RA1RC_1LD0LE_0LG1LF_1RA1LE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_266_19 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1LC_1RD0RE_1RG1RF_1LA1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RA1RC_1LD0LE_1LG1LF_1RA1LE_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_266_20 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LF0RD_0LG1RE_1RC0RA_1LE1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RF0LD_0RG1LE_1LC0LA_1RE1RA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_266_21 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LF0RD_1LG1RE_1RC0RA_1LE1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RF0LD_1RG1LE_1LC0LA_1RE1RA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_266_22 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RA1LA_1LF0RE_1LA1RG_---1LC_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1LA1RA_1RF0LE_1RA1LG_---1RC_1LF0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_266_23 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RE1LA_1RF0RC_1RF0RF_1RA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1LE1RA_1LF0LC_1LF0LF_1LA0RG_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_266_24 : ~halts (TM_from_str "1RB0LC_1LC1RE_---0LD_1RE1LG_1RF0RB_1RA1RF_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_---0RD_1LE1RG_1LF0LB_1LA1LF_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
