(* CTL7D_109.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 109) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_00 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RF1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_01 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RF1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_02 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RG0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_03 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RG0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_04 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LG0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RG0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_05 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RG0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_06 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LG0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RG0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_07 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LG1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RG1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_08 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RG1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_09 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LG1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RG1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_10 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LA0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_11 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LA0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_12 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_13 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LA0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_14 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LA0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_15 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LA1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_16 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LA1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_17 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LA1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_18 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LB0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_19 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LB0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_20 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LB0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_21 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LB0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_22 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LB0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_23 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LB1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_24 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LB1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
