(* CTL7D_167.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 167) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_167_00 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RG_1LE0LA_1RA0LD_1LD0RE_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD1LG_1RE0RA_1LA0RD_1RD0LE_0RF0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_167_01 : ~halts (TM_from_str "1RB1RF_0RC0LC_0LD0LG_1LE---_1RA1LF_0RA1RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_0RD0RG_1RE---_1LA1RF_0LA1LG_1LA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_167_02 : ~halts (TM_from_str "1RB1RF_0RC0LC_0LD0RE_1LB---_1RA1LG_1LE1RB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_0RD0LE_1RB---_1LA1RG_1RE1LB_0RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_167_03 : ~halts (TM_from_str "1RB1RF_0RC0LD_0LD---_1RE0LE_1LE0LF_1RG1LF_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_0RD---_1LE0RE_1RE0RF_1LG1RF_0LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_167_04 : ~halts (TM_from_str "1RB1RF_0RC0LE_0RD0LF_1RE0LG_1LB0RG_1LC1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_0LD0RF_1LE0RG_1RB0LG_1RC1RB_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_167_05 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD0LE_1RE0LA_1LC1LB_1RB0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD0RE_1LE0RA_1RC1RB_1LB0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_167_06 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD0LE_1RE1RB_1LC1LB_1LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD0RE_1LE1LB_1RC1RB_1RD0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_167_07 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD1RG_1LE0LD_1RF1LC_---0LB_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD1LG_1RE0RD_1LF1RC_---0RB_0RF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_167_08 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LD_1LE0RG_0LC0RA_1LC1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1LD0RD_1RE0LG_0RC0LA_1RC1LA_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_167_09 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LD_1LE1RG_0LC0RA_1LC1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1LD0RD_1RE1LG_0RC0LA_1RC1LA_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_167_10 : ~halts (TM_from_str "1RB1RF_0RC0RB_1LD---_1LE1LF_1RA0LD_0RE0LG_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LB_1RD---_1RE1RF_1LA0RD_0LE0RG_0LD0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_167_11 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD0LE_1RE0LC_1RA1LC_0RG0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_1RD0RE_1LE0RC_1LA1RC_0LG0LB_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_167_12 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD0LE_1RE0LC_1RA1LC_0RG0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_1RD0RE_1LE0RC_1LA1RC_0LG0LB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_167_13 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD0LE_1RE0LC_1RA1LC_1LB0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_1RD0RE_1LE0RC_1LA1RC_1RB0LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_167_14 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD0LE_1RE0LC_1RA1LC_1LE0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_1RD0RE_1LE0RC_1LA1RC_1RE0LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_167_15 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD0LE_1RE0LC_1RA1LC_1RG0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_1RD0RE_1LE0RC_1LA1RC_1LG0LB_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_167_16 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD0LE_1RE0LC_1RA1LC_1RG0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_1RD0RE_1LE0RC_1LA1RC_1LG0LB_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_167_17 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD0LE_1RE0LC_1RA1LC_1RG0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_1RD0RE_1LE0RC_1LA1RC_1LG0LB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_167_18 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD0LE_1RE0LC_1RA1LC_1RG0RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_1RD0RE_1LE0RC_1LA1RC_1LG0LB_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_167_19 : ~halts (TM_from_str "1RB1RF_0RC0RF_0LD1RE_1RC1LE_1LD0RA_1LG1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LF_0RD1LE_1LC1RE_1RD0LA_1RG1LD_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_167_20 : ~halts (TM_from_str "1RB1RF_0RC1LC_1RD1RG_1RE0LD_1LE0LA_0LB---_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RC_1LD1LG_1LE0RD_1RE0RA_0RB---_0LE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_167_21 : ~halts (TM_from_str "1RB1RF_0RC1LG_1RD0LE_1RE0LF_1LC1LB_1LD1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RG_1LD0RE_1LE0RF_1RC1RB_1RD1LA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_167_22 : ~halts (TM_from_str "1RB1RF_0RC1RA_1LD1RB_0LE0LD_1RA0LF_0RG0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LA_1RD1LB_0RE0RD_1LA0RF_0LG0LA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_167_23 : ~halts (TM_from_str "1RB1RF_0RC1RA_1LD1RB_0LE0LD_1RA0LF_1LD0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LA_1RD1LB_0RE0RD_1LA0RF_1RD0LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_167_24 : ~halts (TM_from_str "1RB1RF_0RC1RA_1LD1RB_0LE0LD_1RG0LF_1LD0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LA_1RD1LB_0RE0RD_1LG0RF_1RD0LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
