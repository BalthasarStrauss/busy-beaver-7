(* CTL7D_1584.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1584) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1584_00 : ~halts (TM_from_str "1RB1RE_0LC---_1RB1LD_1RA1LG_0RF0RC_1RC0RG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1LB1RD_1LA1RG_0LF0LC_1LC0LG_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1584_01 : ~halts (TM_from_str "1RB1RE_0LC---_1RB1LD_1RA1LG_0RF1RA_1RC0RG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1LB1RD_1LA1RG_0LF1LA_1LC0LG_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1584_02 : ~halts (TM_from_str "1RB1RE_0LC---_1RE1LD_1RA0LC_1LC0RF_1RG0RC_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1LE1RD_1LA0RC_1RC0LF_1LG0LC_1LD0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1584_03 : ~halts (TM_from_str "1RB1RE_0LC0LA_---0LD_1LA1LC_0LF0LB_1RF0RG_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RA_---0RD_1RA1RC_0RF0RB_1LF0LG_1RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1584_04 : ~halts (TM_from_str "1RB1RE_0LC0LB_0RF1LD_1RA0LA_0LF0RD_1RG1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RB_0LF1RD_1LA0RA_0RF0LD_1LG1RB_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1584_05 : ~halts (TM_from_str "1RB1RE_0LC0LB_1LD1LC_0RA1RG_1RF1RE_1RD1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RB_1RD1RC_0LA1LG_1LF1LE_1LD1RF_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1584_06 : ~halts (TM_from_str "1RB1RE_0LC0LD_0RD1LD_1LE1LB_0RF1RD_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RD_0LD1RD_1RE1RB_0LF1LD_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1584_07 : ~halts (TM_from_str "1RB1RE_0LC0LD_0RE0LD_1LB1LC_1RA1RF_0RG---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RD_0LE0RD_1RB1RC_1LA1LF_0LG---_1RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1584_08 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RA1LB_1LG1LA_1LC0RF_1RA0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RD_1LA1RB_1RG1RA_1RC0LF_1LA0RB_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1584_09 : ~halts (TM_from_str "1RB1RE_0LC0LE_---0LD_1LE1LF_0RA0LF_1RG1LB_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RE_---0RD_1RE1RF_0LA0RF_1LG1RB_0LD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1584_10 : ~halts (TM_from_str "1RB1RE_0LC0LE_0RA1LD_1LA0LF_1LB1RC_0RE0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RE_0LA1RD_1RA0RF_1RB1LC_0LE0RG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1584_11 : ~halts (TM_from_str "1RB1RE_0LC0LF_0RD0LB_1LE1RF_1RA0RC_1LB1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RF_0LD0RB_1RE1LF_1LA0LC_1RB1LG_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1584_12 : ~halts (TM_from_str "1RB1RE_0LC0LG_0RE0RD_1LB---_1RA0RF_0RG1LA_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RG_0LE0LD_1RB---_1LA0LF_0LG1RA_0LD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1584_13 : ~halts (TM_from_str "1RB1RE_0LC0LG_0RE1LD_1RA0LF_1RF1LB_1LA0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RG_0LE1RD_1LA0RF_1LF1RB_1RA0LA_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1584_14 : ~halts (TM_from_str "1RB1RE_0LC0LG_1LD0LD_1RE1LC_1LD1RF_0RG1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RG_1RD0RD_1LE1RC_1RD1LF_0LG1LA_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1584_15 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RA0LD_1LC1LF_0RF0RB_1RD0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RG_1LA0RD_1RC1RF_0LF0LB_1LD0LC_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1584_16 : ~halts (TM_from_str "1RB1RE_0LC0RA_---1LD_1LE1LG_1RA1LF_1LC0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_---1RD_1RE1RG_1LA1RF_1RC0RG_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1584_17 : ~halts (TM_from_str "1RB1RE_0LC0RA_0LD1LC_1RA1RD_1RF0LG_0RG---_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_0RD1RC_1LA1LD_1LF0RG_0LG---_1LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1584_18 : ~halts (TM_from_str "1RB1RE_0LC0RA_0LD1LC_1RE0LE_1RF0LG_1LC1LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_0RD1RC_1LE0RE_1LF0RG_1RC1RB_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1584_19 : ~halts (TM_from_str "1RB1RE_0LC0RA_0LD1LC_1RE0LE_1RF1LG_1LC1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_0RD1RC_1LE0RE_1LF1RG_1RC1RB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1584_20 : ~halts (TM_from_str "1RB1RE_0LC0RA_1LA0RD_1LC---_1RC0LF_0RB1LG_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_1RA0LD_1RC---_1LC0RF_0LB1RG_1LB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1584_21 : ~halts (TM_from_str "1RB1RE_0LC0RA_1LF0LD_1LA0LG_0RA0RB_0LD1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_1RF0RD_1RA0RG_0LA0LB_0RD1RC_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1584_22 : ~halts (TM_from_str "1RB1RE_0LC0RA_1LF0LD_1LA0LG_0RA0RB_1RF1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_1RF0RD_1RA0RG_0LA0LB_1LF1RC_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1584_23 : ~halts (TM_from_str "1RB1RE_0LC0RA_1LF0LD_1LA1LG_0RA0RB_0LD1LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_1RF0RD_1RA1RG_0LA0LB_0RD1RC_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1584_24 : ~halts (TM_from_str "1RB1RE_0LC0RA_1LF0LD_1LA1LG_0RA0RB_0LD1LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_1RF0RD_1RA1RG_0LA0LB_0RD1RC_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
