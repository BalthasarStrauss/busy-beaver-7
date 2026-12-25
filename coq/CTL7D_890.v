(* CTL7D_890.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 890) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_890_00 : ~halts (TM_from_str "1RB1LB_1LA0LC_1LD0LD_1RE0LC_1RF0RG_1LA---_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0RC_1RD0RD_1LE0RC_1LF0LG_1RA---_1LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_890_01 : ~halts (TM_from_str "1RB1LB_1LA0LC_1LF1LD_1RE1RB_1LB0RD_---0LG_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0RC_1RF1RD_1LE1LB_1RB0LD_---0RG_1RB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_890_02 : ~halts (TM_from_str "1RB1LB_1LA0RC_0LD1LC_1LG1LE_1RF0LF_0RA0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0LC_0RD1RC_1RG1RE_1LF0RF_0LA0LE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_890_03 : ~halts (TM_from_str "1RB1LB_1LA0RC_0RD0LD_0LE---_1RG0LF_1RC0LG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0LC_0LD0RD_0RE---_1LG0RF_1LC0RG_0LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_890_04 : ~halts (TM_from_str "1RB1LB_1LA0RC_0RD0LD_0LE---_1RG0LF_1RE0LG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0LC_0LD0RD_0RE---_1LG0RF_1LE0RG_0LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_890_05 : ~halts (TM_from_str "1RB1LB_1LA0RC_1LE0RD_0RB0LD_1LF---_0LG0LE_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0LC_1RE0LD_0LB0RD_1RF---_0RG0RE_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_890_06 : ~halts (TM_from_str "1RB1LB_1LA0RC_1LE1RD_0RB0RC_1LF0LG_0RA0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0LC_1RE1LD_0LB0LC_1RF0RG_0LA0RE_0RB---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_890_07 : ~halts (TM_from_str "1RB1LB_1LA0RC_1LE1RD_0RB0RC_1LF0LG_0RA0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0LC_1RE1LD_0LB0LC_1RF0RG_0LA0RE_1RC---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_890_08 : ~halts (TM_from_str "1RB1LB_1LA0RC_1LF0RD_0LE1LD_0RA0LF_1LE0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0LC_1RF0LD_0RE1RD_0LA0RF_1RE0RG_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_890_09 : ~halts (TM_from_str "1RB1LB_1LA0RC_1RD1RB_1LE0LG_1LF0LE_1LB1LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0LC_1LD1LB_1RE0RG_1RF0RE_1RB1RD_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_890_10 : ~halts (TM_from_str "1RB1LB_1LA1LC_0LE1RD_0RF0RC_0LA0RG_1LE1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1RC_0RE1LD_0LF0LC_0RA0LG_1RE1RA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_890_11 : ~halts (TM_from_str "1RB1LB_1LA1LC_0RE0LD_1LC0LB_---1RF_0RB1RG_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1RC_0LE0RD_1RC0RB_---1LF_0LB1LG_1LC0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_890_12 : ~halts (TM_from_str "1RB1LB_1LA1LC_1LG0RD_---1RE_1RC1RF_0RA0LG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1RC_1RG0LD_---1LE_1LC1LF_0LA0RG_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_890_13 : ~halts (TM_from_str "1RB1LB_1LA1RC_---0RD_0RA1RE_1RF0LG_0RA0RF_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1LC_---0LD_0LA1LE_1LF0RG_0LA0LF_1RE1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_890_14 : ~halts (TM_from_str "1RB1LB_1LA1RC_0LD0LC_1RD0RE_1RF0LB_1RG0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1LC_0RD0RC_1LD0LE_1LF0RB_1LG0LE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_890_15 : ~halts (TM_from_str "1RB1LB_1LA1RC_0RG0RD_---0RE_0LF0LD_1LF0LB_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1LC_0LG0LD_---0LE_0RF0RD_1RF0RB_1LE0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_890_16 : ~halts (TM_from_str "1RB1LB_1LA1RC_1LG1LD_1RE0LC_0LA0RF_1RE1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1LC_1RG1RD_1LE0RC_0RA0LF_1LE1LB_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_890_17 : ~halts (TM_from_str "1RB1LB_1LA1RC_1RF0LD_1LA0LE_0LF1LC_1RB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1LC_1LF0RD_1RA0RE_0RF1RC_1LB0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_890_18 : ~halts (TM_from_str "1RB1LB_1LB0LC_0LD1LC_1RE---_1RF0RE_0RG0LA_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RB0RC_0RD1RC_1LE---_1LF0LE_0LG0RA_1RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_890_19 : ~halts (TM_from_str "1RB1LB_1LB0LC_1LD0LF_1RE1LD_1LA0RD_---1LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RB0RC_1RD0RF_1LE1RD_1RA0LD_---1RG_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_890_20 : ~halts (TM_from_str "1RB1LB_1LC---_0LD0LD_1LE0LA_1RF0RG_0RA0RE_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC---_0RD0RD_1RE0RA_1LF0LG_0LA0LE_1RB0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_890_21 : ~halts (TM_from_str "1RB1LB_1LC---_0RC0LD_1LE0RF_1LF0RA_1RG0LA_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC---_0LC0RD_1RE0LF_1RF0LA_1LG0RA_1RA1LD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_890_22 : ~halts (TM_from_str "1RB1LB_1LC---_1LG0LD_1LE0RF_1LF0LB_1RD1RC_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC---_1RG0RD_1RE0LF_1RF0RB_1LD1LC_1RE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_890_23 : ~halts (TM_from_str "1RB1LB_1LC0LA_0LD1LD_1RE0LC_0RG0RF_1LA1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_0RD1RD_1LE0RC_0LG0LF_1RA1LF_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_890_24 : ~halts (TM_from_str "1RB1LB_1LC0LA_0RD0LB_1RA0LE_1RE1RF_0RC1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_0LD0RB_1LA0RE_1LE1LF_0LC1LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
