(* CTL7D_093.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 93) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_00 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RE0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_01 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RE0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_02 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RE0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_03 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RE1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_04 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RF0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_05 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RF0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_06 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RF0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_07 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RF0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_08 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RF1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_09 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RF1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_10 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RF1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_11 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RG0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_12 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LG0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RG0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_13 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RG0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_14 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LG0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RG0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_15 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LG1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RG1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_16 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RG1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_17 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LG1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RG1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_18 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1LA0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_19 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_20 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1LA0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_21 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1LA0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_22 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1LA1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_23 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1LA1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_24 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1LA1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
