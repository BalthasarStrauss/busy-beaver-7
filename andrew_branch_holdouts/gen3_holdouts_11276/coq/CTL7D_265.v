(* CTL7D_265.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 265) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_00 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LE0RD_1LE0RB_1LF0RF_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1RE0LD_1RE0LB_1RF0LF_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_01 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LE0RD_1LE0RB_1LF0RG_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1RE0LD_1RE0LB_1RF0LG_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_02 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LE0RD_1LE0RB_1LF1LA_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1RE0LD_1RE0LB_1RF1RA_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_03 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LE0RD_1LE0RB_1LF1LB_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1RE0LD_1RE0LB_1RF1RB_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_04 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LE0RD_1LE0RB_1LF1LC_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1RE0LD_1RE0LB_1RF1RC_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_05 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LE0RD_1LE0RB_1LF1LD_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1RE0LD_1RE0LB_1RF1RD_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_06 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LE0RD_1LE0RB_1LF1LF_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1RE0LD_1RE0LB_1RF1RF_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_07 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LE0RD_1LE0RB_1LF1LG_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1RE0LD_1RE0LB_1RF1RG_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_08 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LE0RD_1LE0RB_1LF1RA_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1RE0LD_1RE0LB_1RF1LA_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_09 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LE0RD_1LE0RB_1LF1RB_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1RE0LD_1RE0LB_1RF1LB_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_10 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LE0RD_1LE0RB_1LF1RC_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1RE0LD_1RE0LB_1RF1LC_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_11 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LE0RD_1LE0RB_1LF1RD_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1RE0LD_1RE0LB_1RF1LD_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_12 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LE0RD_1LE0RB_1LF1RE_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1RE0LD_1RE0LB_1RF1LE_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_13 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LE0RD_1LE0RB_1LF1RF_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1RE0LD_1RE0LB_1RF1LF_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_14 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LE0RD_1LE0RB_1LF1RG_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1RE0LD_1RE0LB_1RF1LG_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_15 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RE0RD_1LE0RB_1LF0LA_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1LE0LD_1RE0LB_1RF0RA_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_16 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RE0RD_1LE0RB_1LF0LB_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1LE0LD_1RE0LB_1RF0RB_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_17 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RE0RD_1LE0RB_1LF0LC_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1LE0LD_1RE0LB_1RF0RC_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_18 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RE0RD_1LE0RB_1LF0LD_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1LE0LD_1RE0LB_1RF0RD_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_19 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RE0RD_1LE0RB_1LF0LF_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1LE0LD_1RE0LB_1RF0RF_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_20 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RE0RD_1LE0RB_1LF0LG_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1LE0LD_1RE0LB_1RF0RG_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_21 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RE0RD_1LE0RB_1LF0RA_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1LE0LD_1RE0LB_1RF0LA_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_22 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RE0RD_1LE0RB_1LF0RB_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1LE0LD_1RE0LB_1RF0LB_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_23 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RE0RD_1LE0RB_1LF0RD_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1LE0LD_1RE0LB_1RF0LD_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_24 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RE0RD_1LE0RB_1LF0RG_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1LE0LD_1RE0LB_1RF0LG_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
