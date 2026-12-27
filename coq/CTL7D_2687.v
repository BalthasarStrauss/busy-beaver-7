(* CTL7D_2687.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2687) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2687_00 : ~halts (TM_from_str "1RB1LC_0LA1LA_0LD0RB_1RE0LE_0RF0LG_1LA0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RA_0RD0LB_1LE0RE_0LF0RG_1RA0LC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2687_01 : ~halts (TM_from_str "1RB1LC_0LA1LA_1RD1LG_---1RE_0RF1RD_1RA0RG_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RA_1LD1RG_---1LE_0LF1LD_1LA0LG_0LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2687_02 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RE1LE_---1RF_0RA1RG_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LE1RE_---1LF_0LA1LG_0LB1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2687_03 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1RE_1LF1LB_---1RG_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1LE_1RF1RB_---1LG_1RA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2687_04 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LF_0RG1RE_0RB0RC_1RE1LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RF_0LG1LE_0LB0LC_1LE1RC_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2687_05 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0RF_0RG1LE_0RB1RE_1LA1LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0LF_0LG1RE_0LB1LE_1RA1RB_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2687_06 : ~halts (TM_from_str "1RB1LC_0LC1LB_1RE0LD_1LA0LG_0LA0RF_0RA1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RB_1LE0RD_1RA0RG_0RA0LF_0LA1RG_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2687_07 : ~halts (TM_from_str "1RB1LC_0LC1RE_0RD1LD_1LA0LD_0RF1RD_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_0LD1RD_1RA0RD_0LF1LD_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2687_08 : ~halts (TM_from_str "1RB1LC_0RC0LA_1RD1LA_1LE0RA_0LA1LF_1LG0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RA_1LD1RA_1RE0LA_0RA1RF_1RG0LG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2687_09 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LC1LD_0LE0LA_0RA0LG_1RD0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RC1RD_0RE0RA_0LA0RG_1LD0LF_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2687_10 : ~halts (TM_from_str "1RB1LC_0RC1RB_0RD1RG_1LE0LD_1LF0RF_1LA1LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_0LD1LG_1RE0RD_1RF0LF_1RA1RD_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2687_11 : ~halts (TM_from_str "1RB1LC_0RC1RG_1RD0LE_1LC0RE_1LC0LF_1RA1LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_1LD0RE_1RC0LE_1RC0RF_1LA1RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2687_12 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD1LF_1RA0RE_0RG1LA_1RD0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD1RF_1LA0LE_0LG1RA_1LD0RA_---0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2687_13 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD1RE_1RA1RB_1RF1LF_---1LG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD1LE_1LA1LB_1LF1RF_---1RG_1LD0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2687_14 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LA_0RE0LD_1RF---_1RB0LD_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RA_0LE0RD_1LF---_1LB0RD_1LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2687_15 : ~halts (TM_from_str "1RB1LC_1LA1LE_1RD1LG_1LB0LE_0LF0RF_1RC0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RE_1LD1RG_1RB0RE_0RF0LF_1LC0RC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2687_16 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD0LE_0LG1RE_1RB0LF_---0RC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1LD0RE_0RG1LE_1LB0RF_---0LC_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2687_17 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RF0RE_1LA1RB_1LB1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0LF0LE_1RA1LB_1RB1LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2687_18 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RF0RE_1LA1RB_1LE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0LF0LE_1RA1LB_1RE1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2687_19 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RD0LF_1RF0RE_1RB1RE_0LA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LD0RF_1LF0LE_1LB1LE_0RA1LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2687_20 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD0LA_1RG0LB_0RF1RA_0RD0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD0RA_1LG0RB_0LF1LA_0LD0RG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2687_21 : ~halts (TM_from_str "1RB1LC_1LC0LB_1LD1LA_0RE1LF_1RB0RD_1RE1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RB_1RD1RA_0LE1RF_1LB0LD_1LE1RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2687_22 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LA0LD_1LE---_0LC0LB_1LC0RG_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RA0RD_1RE---_0RC0RB_1RC0LG_1LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2687_23 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LG0LD_0LE0LA_1LA1LF_1RA1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RG0RD_0RE0RA_1RA1RF_1LA1LB_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2687_24 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RF1LD_1LE0LF_0RA0LD_1LD0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LG_1LF1RD_1RE0RF_0LA0RD_1RD0LE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
