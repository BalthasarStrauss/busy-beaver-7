(* CTL7D_243.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 243) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_00 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1LG1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1RG1RD_0LE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_01 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1LG1LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1RG1RD_0LF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_02 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1LG1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1RG1RD_1RA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_03 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1LG1LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1RG1RD_1RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_04 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1LG1LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1RG1RD_1RC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_05 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1LG1LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1RG1RD_1RD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_06 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1LG1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1RG1RD_1RE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_07 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1LG1LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1RG1RD_1RF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_08 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1LG1LD_1LG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1RG1RD_1RG---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_09 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1LG1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1RG1RD_1LA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_10 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1LG1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1RG1RD_1LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_11 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1LG1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1RG1RD_1LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_12 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1LG1LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1RG1RD_1LD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_13 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1LG1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1RG1RD_1LE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_14 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1LG1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1RG1RD_1LF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_15 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1RG1LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1LG1RD_0RA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_16 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1RG1LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1LG1RD_0RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_17 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1RG1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1LG1RD_0RC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_18 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1RG1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1LG1RD_0RD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_19 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1RG1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1LG1RD_0RE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_20 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1RG1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1LG1RD_0RF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_21 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1RG1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1LG1RD_0LA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_22 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1RG1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1LG1RD_0LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_23 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1RG1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1LG1RD_0LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_243_24 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1RG1LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_1LE0RD_1LG1RD_0LD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
