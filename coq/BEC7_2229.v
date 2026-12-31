(* BEC7_2229.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2229) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=10 *)
Lemma bec7_2229_00 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RB_0LD1LE_1LF0RG_1LA1LE_0RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LB_0RD1RE_1RF0LG_1RA1RE_0LC1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C D [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2229_01 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RA_0RE1LF_1RF1LC_0LD1RG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LA_0LE1RF_1LF1RC_0RD1LG_0LB0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B F [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2229_02 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RA_1LE1RF_0RD1LF_0LE1RG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LA_1RE1LF_0LD1RF_0RE1LG_0LB0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B F [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2229_03 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RD_1LE1RF_0LF0LF_1RB0RG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LD_1RE1LF_0RF0RF_1LB0LG_0RE0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2229_04 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RD_1LE1RF_1RB0LE_0LF0RG_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LD_1RE1LF_1LB0RE_0RF0LG_1RA0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2229_05 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_0LE0RA_0LG0RF_1LE1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_0RE0LA_0RG0LF_1RE1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2229_06 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0LG_1RB0LE_0RG0RD_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0RG_1LB0RE_0LG0LD_1LF0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2229_07 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RA_1RB0LE_0LE1RG_0RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LA_1LB0RE_0RE1LG_0LF0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2229_08 : ~halts (TM_from_str "1RB---_0RC1RC_0LD0RG_0LE1LD_0RG0LF_1LG0LF_1LA0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2229_09 : ~halts (TM_from_str "1RB---_0RC1RC_0LD0RG_0LE1LD_0RG0LF_1LG0LF_1LA1LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2229_10 : ~halts (TM_from_str "1RB---_0RC1RC_0LD0RG_0LE1LD_0RG0LF_1LG1RB_1LA0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2229_11 : ~halts (TM_from_str "1RB---_0RC1RC_0LD0RG_0LE1LD_0RG0LF_1LG1RB_1LA1LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2229_12 : ~halts (TM_from_str "1RB---_0RC1RC_0LD0RG_0LE1LD_0RG0LF_1LG1RD_1LA1LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2229_13 : ~halts (TM_from_str "1RB---_0RC1RC_0LD0RG_1LE1LD_1RB1RF_1LG0LF_1LA0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2229_14 : ~halts (TM_from_str "1RB---_0RC1RC_0LD1LG_1LE0RF_1LF0LE_0LA1LD_1RG0RB") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E C [1] [1] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1100 *)
Lemma bec7_2229_15 : ~halts (TM_from_str "1RB---_0RC1RC_1LD1RG_1LE1LF_0RE0LF_0LG0LE_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LC_1RD1LG_1RE1RF_0LE0RF_0RG0RE_1LA1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B F [1] [0] [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=7 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2229_17 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0RC_1LE1RA_0LG0LF_0RB0LF_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0LC_1RE1LA_0RG0RF_0LB0RF_0LA0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B F [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2229_18 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0RC_1LE1RA_1RF0LE_0RB1RG_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0LC_1RE1LA_1LF0RE_0LB1LG_0LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2229_19 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0RE_1LE1RA_0LG0LF_0RB0LF_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0LE_1RE1LA_0RG0RF_0LB0RF_0LA0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B F [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2229_20 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0RF_1LE1RA_0LG0LF_0RB0LF_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0LF_1RE1LA_0RG0RF_0LB0RF_0LA0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B F [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2229_22 : ~halts (TM_from_str "1RB---_0RC1RE_0LD0RB_1RE0RF_1LF0RE_0LA1LG_1RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_0RD0LB_1LE0LF_1RF0LE_0RA1RG_1LD0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F G [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)
