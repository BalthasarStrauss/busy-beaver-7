(* BEC7_2238.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2238) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=001 *)
Lemma bec7_2238_01 : ~halts (TM_from_str "1RB---_1LC1LD_1RE0LD_1RE1LG_1RF0RE_1LG1RC_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1LE0RD_1LE1RG_1LF0LE_1RG1LC_0RA0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C G [1] [1] [1;0;1] [0;0;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2238_03 : ~halts (TM_from_str "1RB---_1LC1LD_1RG0LD_1LE0RC_0LF0LB_1RC0LA_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1LG0RD_1RE0LC_0RF0RB_1LC0RA_1LD0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat D B [1] [0] [1;1;0] [1;0;0] [1;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2238_04 : ~halts (TM_from_str "1RB---_1LC1LE_0RD0LC_1LB1RE_1RG1RF_0RG1RA_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0LD0RC_1RB1LE_1LG1LF_0LG1LA_0RB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2238_07 : ~halts (TM_from_str "1RB---_1LC1LG_0RC0LD_0LE1LC_1RF1LE_1RA0RC_0RD1RG") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E C [1] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2238_08 : ~halts (TM_from_str "1RB---_1LC1LG_0RD1RC_0RE1RG_1LE0LF_1RB0LF_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0LD1LC_0LE1LG_1RE0RF_1LB0RF_1LA0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2238_09 : ~halts (TM_from_str "1RB---_1LC1LG_0RD1RC_0RE1RG_1LE0LF_1RB0LF_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0LD1LC_0LE1LG_1RE0RF_1LB0RF_1LA0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2238_10 : ~halts (TM_from_str "1RB---_1LC1LG_1RF0LD_0RE1LA_1LB0LC_1LC0RG_0LE0RF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2238_11 : ~halts (TM_from_str "1RB---_1LC1RA_0RD0LC_1LB1RE_1RG1RF_0RG0LD_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LD0RC_1RB1LE_1LG1LF_0LG0RD_0RB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2238_12 : ~halts (TM_from_str "1RB---_1LC1RA_0RD0LC_1LB1RE_1RG1RF_0RG0RA_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LD0RC_1RB1LE_1LG1LF_0LG0LA_0RB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2238_13 : ~halts (TM_from_str "1RB---_1LC1RA_0RE0LD_1LC0LC_1LB1RF_1RG0RB_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LE0RD_1RC0RC_1RB1LF_1LG0LB_0RB0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2238_14 : ~halts (TM_from_str "1RB---_1LC1RA_0RE0LD_1LC0LC_1LD1RF_1RG0RB_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LE0RD_1RC0RC_1RD1LF_1LG0LB_0RB0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2238_15 : ~halts (TM_from_str "1RB---_1LC1RA_0RE0LD_1LC0LC_1LD1RF_1RG0RB_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LE0RD_1RC0RC_1RD1LF_1LG0LB_1LB0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2238_16 : ~halts (TM_from_str "1RB---_1LC1RA_0RE0LD_1LC0LC_1LD1RF_1RG0RD_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LE0RD_1RC0RC_1RD1LF_1LG0LD_0RB0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2238_17 : ~halts (TM_from_str "1RB---_1LC1RA_0RE0LD_1LC0LC_1LD1RF_1RG0RD_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LE0RD_1RC0RC_1RD1LF_1LG0LD_1LB0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2238_18 : ~halts (TM_from_str "1RB---_1LC1RA_0RE0LD_1RA0LC_1RF1RE_1RG1LG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LE0RD_1LA0RC_1LF1LE_1LG1RG_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2238_19 : ~halts (TM_from_str "1RB---_1LC1RA_0RF0LD_1RE0LC_1RB0RF_1RG1RF_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LF0RD_1LE0RC_1LB0LF_1LG1LF_1LE1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2238_20 : ~halts (TM_from_str "1RB---_1LC1RA_0RF0LD_1RE1LE_0LB1RC_0RC1RG_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LF0RD_1LE1RE_0RB1LC_0LC1LG_0LE0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat A E [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=01 *)
Lemma bec7_2238_21 : ~halts (TM_from_str "1RB---_1LC1RA_1LD0LC_0LE0RC_0RF0LB_0RG0RE_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RD0RC_0RE0LC_0LF0RB_0LG0LE_1RB1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A C [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2238_22 : ~halts (TM_from_str "1RB---_1LC1RA_1LE1LD_0LC1RG_1RF0RD_0RB0RE_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RE1RD_0RC1LG_1LF0LD_0LB0LE_1LE0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)
