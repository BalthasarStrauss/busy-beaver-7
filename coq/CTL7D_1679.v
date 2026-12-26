(* CTL7D_1679.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1679) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1679_00 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0LC_0LG1RA_1LF0RD_0LG1LF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0RC_0RG1LA_1RF0LD_0RG1RF_0RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1679_01 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0LD_1RE0LC_1LF0RD_1LC1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0RD_1LE0RC_1RF0LD_1RC1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1679_02 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0LD_1RE0LC_1RF0RD_1LC1RG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0RD_1LE0RC_1LF0LD_1RC1LG_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1679_03 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0LD_1RE0LC_1RF0RD_1LC1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0RD_1LE0RC_1LF0LD_1RC1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1679_04 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0LD_1RE0LC_1RF1LF_1LC1RG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0RD_1LE0RC_1LF1RF_1RC1LG_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1679_05 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0LE_1RF1LC_1LC0RG_1LE1RF_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0RE_1LF1RC_1RC0LG_1RE1LF_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1679_06 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0LG_0RA1RA_1LF0RF_1RA1LC_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0RG_0LA1LA_1RF0LF_1LA1RC_0RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1679_07 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RA_0LE1LD_1RB1RF_1RG0RA_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LA_0RE1RD_1LB1LF_1LG0LA_0LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1679_08 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RE_0LA1LC_0LG0RF_0RB1RE_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LE_0RA1RC_0RG0LF_0LB1LE_1LB0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1679_09 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RG_1LF0LE_1RG0LD_1LE0LD_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LG_1RF0RE_1LG0RD_1RE0RD_0RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1679_10 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1LA_0LA1LD_1RG0RF_0RD1RA_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD1RA_0RA1RD_1LG0LF_0LD1LA_0LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1679_11 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1LC_0LE0LD_0LF1RA_1RF0RG_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD1RC_0RE0RD_0RF1LA_1LF0LG_1LC1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1679_12 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1LE_0LE1LD_1RB1RF_1RG0RA_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD1RE_0RE1RD_1LB1LF_1LG0LA_0LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1679_13 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1LE_1RE0LC_1RF0RG_0RA0LD_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD1RE_1LE0RC_1LF0LG_0LA0RD_1LE1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1679_14 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RF_1LG0LA_1LD0LE_1LC0RG_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD1LF_1RG0RA_1RD0RE_1RC0LG_0LF1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1679_15 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RG_0LE0LD_1RF1LC_1RE0RD_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD1LG_0RE0RD_1LF1RC_1LE0LD_1RA0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1679_16 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0LD_1RE0LC_1RF1LG_1LC1RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1LD0RD_1LE0RC_1LF1RG_1RC1LG_0LA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1679_17 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0LF_1LA1RF_1RG0LC_1LE0RG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1LD0RF_1RA1LF_1LG0RC_1RE0LG_1RF0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1679_18 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0LG_0LA1LA_1LF0RF_1RA1LC_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1LD0RG_0RA1RA_1RF0LF_1LA1RC_0RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1679_19 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0LG_0LA1RE_1LF0RF_1RA1LC_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1LD0RG_0RA1LE_1RF0LF_1LA1RC_0RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1679_20 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RB_1LE0RE_0RA0LF_1RC0LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LB_1RE0LE_0LA0RF_1LC0RG_1RF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1679_21 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RB_1LE1RG_1LF0LF_1RC0LE_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LB_1RE1LG_1RF0RF_1LC0RE_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1679_22 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RD_0LE0LD_0LG1LF_1RD1LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LD_0RE0RD_0RG1RF_1LD1RF_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1679_23 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RF_1LE0RE_0RA0LF_1RC0LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LF_1RE0LE_0LA0RF_1LC0RG_1RF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1679_24 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RF_1LE1RG_1LF0LF_1RC0LE_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LF_1RE1LG_1RF0RF_1LC0RE_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
