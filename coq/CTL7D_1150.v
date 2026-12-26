(* CTL7D_1150.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1150) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1150_00 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RA_1LA1RF_1LA0LA_1RG---_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LA_1RA1LF_1RA0RA_1LG---_0RG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1150_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_0RA1LA_1RF0LA_0LD1RG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD---_0LA1RA_1LF0RA_0RD1LG_0RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1150_02 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD1RA_1LE1RC_1LC0LF_1LE0LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD1LA_1RE1LC_1RC0RF_1RE0RB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1150_03 : ~halts (TM_from_str "1RB0LE_1RC1LE_1RD0RG_1LB0RE_1RF0LA_0LC---_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_1LD0LG_1RB0LE_1LF0RA_0RC---_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1150_04 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0RG_1RE1LD_1RF1LA_1LE---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1LD0LG_1LE1RD_1LF1RA_1RE---_1LA1LG") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1150_05 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB1RF_0LE1LD_0RF0LG_1RC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RB1LF_0RE1RD_0LF0RG_1LC0LA_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1150_06 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0LF_0LE0LG_1RA1LA_0RD0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0RF_0RE0RG_1LA1RA_0LD0LE_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1150_07 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1LD_0LE1LC_1RF1LE_0RA0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD1RD_0RE1RC_1LF1RE_0LA0RD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1150_08 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD---_1RE0RA_1LF1RG_1LA0LA_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD---_1LE0LA_1RF1LG_1RA0RA_1LD0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1150_09 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD---_1LE0RG_0LF0LA_1RA0LA_0RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD---_1RE0LG_0RF0RA_1LA0RA_0LE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1150_10 : ~halts (TM_from_str "1RB0LF_0LC0LC_1LD1LC_1RE0RA_---0RF_1LG0RC_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RC_1RD1RC_1LE0LA_---0LF_1RG0LC_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1150_11 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LE1RD_0RC1RG_1LF0LF_1RB0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RE1LD_0LC1LG_1RF0RF_1LB0RE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1150_12 : ~halts (TM_from_str "1RB0LF_0LC0RB_0LE0RD_1RE1RD_1LF1LC_---0LG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LB_0RE0LD_1LE1LD_1RF1RC_---0RG_1LA1RG") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1150_13 : ~halts (TM_from_str "1RB0LF_0LC0RC_0LG1RD_1LC1RE_1LA0RE_0LA0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LC_0RG1LD_1RC1LE_1RA0LE_0RA0RD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1150_14 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RG0RD_1RE---_1LF1RF_1LA0LE_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LC_1LG0LD_1LE---_1RF1LF_1RA0RE_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1150_15 : ~halts (TM_from_str "1RB0LF_0LC0RD_---1LA_1RE0RD_1RB0LD_0LE0LG_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_---1RA_1LE0LD_1LB0RD_0RE0RG_0RE0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1150_16 : ~halts (TM_from_str "1RB0LF_0LC1LC_0LD1LC_1RE0LE_1RA1LF_---0RG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RC_0RD1RC_1LE0RE_1LA1RF_---0LG_0LC1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1150_17 : ~halts (TM_from_str "1RB0LF_0LC1LG_0RD1LB_1RE0LE_1RA1LF_---0RB_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RG_0LD1RB_1LE0RE_1LA1RF_---0LB_0RD1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1150_18 : ~halts (TM_from_str "1RB0LF_0LC1RC_0RG1RD_0RE1RB_1RF1RD_1LA1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LC_0LG1LD_0LE1LB_1LF1LD_1RA1RF_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1150_19 : ~halts (TM_from_str "1RB0LF_0RC0LD_0RD1RE_1LB1LG_1LA0RB_1LD0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_0LD1LE_1RB1RG_1RA0LB_1RD0LF_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1150_20 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LA1RG_1LC1RE_1LF---_0RD0LA_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_1RA1LG_1RC1LE_1RF---_0LD0RA_1RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1150_21 : ~halts (TM_from_str "1RB0LF_0RC0LE_0RD0LA_1LE0LA_1LF1LG_1LB1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_0LD0RA_1RE0RA_1RF1RG_1RB1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1150_22 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD1RG_1RE0LE_1LA1LD_0LE0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD1LG_1LE0RE_1RA1RD_0RE0RD_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1150_23 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LC1RD_0LG0LE_1RE1LF_1LA0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RC1LD_0RG0RE_1LE1RF_1RA0RD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1150_24 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0RD_1LE0RE_0LF0RG_1RA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0LD_1RE0LE_0RF0LG_1LA0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
