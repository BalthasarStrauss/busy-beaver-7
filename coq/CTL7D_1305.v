(* CTL7D_1305.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1305) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1305_00 : ~halts (TM_from_str "1RB1LG_1RC1RF_0LD0RA_1LE1RD_1RC0LF_1RA0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_0RD0LA_1RE1LD_1LC0RF_1LA0RD_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1305_01 : ~halts (TM_from_str "1RB1LG_1RC1RF_0LD1RA_0RA0LE_---1RF_1LC0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_0RD1LA_0LA0RE_---1LF_1RC0RG_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1305_02 : ~halts (TM_from_str "1RB1LG_1RC1RF_0RD1RD_1LE0RE_0LB0LA_0LC---_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_0LD1LD_1RE0LE_0RB0RA_0RC---_1RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1305_03 : ~halts (TM_from_str "1RB1LG_1RC1RF_0RD1RD_1LE0RE_0LB0LA_1LE---_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_0LD1LD_1RE0LE_0RB0RA_1RE---_0RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1305_04 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0LE_0LA0LC_1LC0RA_0LF0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD0RE_0RA0RC_1RC0LA_0RF0LB_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1305_05 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0LE_0LA0LC_1LC0RA_0LF0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD0RE_0RA0RC_1RC0LA_0RF0LB_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1305_06 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0LE_0LA0LC_1LC0RA_0LF0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD0RE_0RA0RC_1RC0LA_0RF0LB_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1305_07 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RA_1LE1RD_1RC0LF_1RA0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD0LA_1RE1LD_1LC0RF_1LA0RD_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1305_08 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RD_0RB0LE_0LA1LC_0LE0RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD0LD_0LB0RE_0RA1RC_0RE0LB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1305_09 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RE_0LD0LE_0RC1LA_0RB0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD0LE_0RD0RE_0LC1RA_0LB0RC_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1305_10 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RE_1LA1LC_0RG0LC_---1LE_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD0LE_1RA1RC_0LG0RC_---1RE_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1305_11 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RG_1LA1LE_---0RF_0RA1LC_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD0LG_1RA1RE_---0LF_0LA1RC_0LC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1305_12 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RG_1LA1LE_---1LD_0RA1LC_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD0LG_1RA1RE_---1RD_0LA1RC_0LC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1305_13 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD1LE_---1LE_1LA0LB_1LC1RA_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD1RE_---1RE_1RA0RB_1RC1LA_0RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1305_14 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD1LE_---1RE_1LA0LB_1LC1RA_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD1RE_---1LE_1RA0RB_1RC1LA_0RC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1305_15 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD1LF_0LE0RE_1LA1LC_1LC0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD1RF_0RE0LE_1RA1RC_1RC0LB_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1305_16 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD1RA_1LA0LE_---0LF_1LC0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD1LA_1RA0RE_---0RF_1RC0RG_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1305_17 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD1RA_1LA0LE_---0RC_1LC0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD1LA_1RA0RE_---0LC_1RC0RG_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1305_18 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD1RE_1RF0LC_0RC1RD_---1RG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD1LE_1LF0RC_0LC1LD_---1LG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1305_19 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD---_0RE0RA_1LA0LE_1LG1RE_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1LD---_0LE0LA_1RA0RE_1RG1LE_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1305_20 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD0LG_1RE0RC_0LB1RB_1LC---_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1LD0RG_1LE0LC_0RB1LB_1RC---_1RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1305_21 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD0LG_1RE0RC_1LB1RB_---1LC_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1LD0RG_1LE0LC_1RB1LB_---1RC_1RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1305_22 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD0RA_1LE1RD_1RC0LF_1RA0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1LD0LA_1RE1LD_1LC0RF_1LA0RD_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1305_23 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD1LC_0RE0LE_1LF1RA_1LA0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1LD1RC_0LE0RE_1RF1LA_1RA0LD_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1305_24 : ~halts (TM_from_str "1RB1LG_1RC1RG_1LD0LC_---1LE_1LF1LE_1RA0LF_0RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LG_1RD0RC_---1RE_1RF1RE_1LA0RF_0LF0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
