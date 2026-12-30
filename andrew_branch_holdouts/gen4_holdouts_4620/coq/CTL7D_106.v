(* CTL7D_106.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 106) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_00 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF0LG_1RA0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF0RG_1LA0RF_---0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_01 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF0LG_1RA0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF0RG_1LA0RF_---0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_02 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF0LG_1RA0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF0RG_1LA0RF_---0RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_03 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF0LG_1RA0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF0RG_1LA0RF_---0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_04 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF0LG_1RA0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF0RG_1LA0RF_---0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_05 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF0LG_1RA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF0RG_1LA0RF_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_06 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF0LG_1RA0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF0RG_1LA0RF_---0LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_07 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF0LG_1RA0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF0RG_1LA0RF_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_08 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF0LG_1RA0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF0RG_1LA0RF_---0LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_09 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF0LG_1RA0LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF0RG_1LA0RF_---1RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_10 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF0LG_1RA0LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF0RG_1LA0RF_---1RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_11 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF0LG_1RA0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF0RG_1LA0RF_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_12 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF0LG_1RA0LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF0RG_1LA0RF_---1RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_13 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF0LG_1RA0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF0RG_1LA0RF_---1RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_14 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF0LG_1RA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF0RG_1LA0RF_---1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_15 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF0LG_1RA0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF0RG_1LA0RF_---1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_16 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF0LG_1RA0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF0RG_1LA0RF_---1LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_17 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF0LG_1RA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF0RG_1LA0RF_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_18 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF0LG_1RA0LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF0RG_1LA0RF_---1LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_19 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF1LG_1RA0LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF1RG_1LA0RF_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_20 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF1LG_1RA0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF1RG_1LA0RF_---0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_21 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF1LG_1RA0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF1RG_1LA0RF_---0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_22 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF1LG_1RA0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF1RG_1LA0RF_---0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_23 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF1LG_1RA0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF1RG_1LA0RF_---0RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_106_24 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RE0RD_1LE0RB_1LF1LG_1RA0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LE0LD_1RE0LB_1RF1RG_1LA0RF_---0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
