(* CTL7D_240.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 240) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_00 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LB_1RA0RC_0RB0RF_0RE1LG_0RD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_01 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LB_1RA0RC_0RB0RF_0RE1LG_0RE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LB_1RA0RC_0RB0RF_0RE1LG_0LA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_03 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LB_1RA0RC_0RB0RF_0RE1LG_0LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_04 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LB_1RA0RC_0RB0RF_0RE1LG_0LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_05 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LB_1RA0RC_0RB0RF_0RE1LG_0LD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_06 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LB_1RA0RC_0RB0RF_0RE1LG_0LE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_07 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LB_1RA0RC_0RB0RF_0RE1LG_1RA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_08 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LB_1RA0RC_0RB0RF_0RE1LG_1RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_09 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LB_1RA0RC_0RB0RF_0RE1LG_1RC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_10 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LB_1RA0RC_0RB0RF_0RE1LG_1RD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_11 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LB_1RA0RC_0RB0RF_0RE1LG_1RE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_12 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LB_1RA0RC_0RB0RF_0RE1LG_1LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_13 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LB_1RA0RC_0RB0RF_0RE1LG_1LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_14 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LB_1RA0RC_0RB0RF_0RE1LG_1LD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_15 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LB_1RA0RC_0RB0RF_0RE1LG_1LE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_16 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_0LG1LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_0RG1RD_0RA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_17 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_0LG1LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_0RG1RD_0RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_18 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_0LG1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_0RG1RD_0RC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_19 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_0LG1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_0RG1RD_0RD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_20 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_0LG1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_0RG1RD_0RE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_21 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_0LG1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_0RG1RD_0RF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_22 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_0LG1LD_0LG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_0RG1RD_0RG---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_23 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_0LG1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_0RG1RD_0LA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_240_24 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_0LG1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_0RG1RD_0LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
