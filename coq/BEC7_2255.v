(* BEC7_2255.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2255) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2255_00 : ~halts (TM_from_str "1RB0LA_0LC1RB_1LE1RD_0RC1RF_1LE0LA_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_1RE1LD_0LC1LF_1RE0RA_1RB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2255_04 : ~halts (TM_from_str "1RB0LA_0LC1RD_0LF1LD_0LE0RG_1RC---_1LA1LF_1LE0RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2255_08 : ~halts (TM_from_str "1RB0LA_0LC1RD_1LF0RD_0RE1RA_1LC0RA_0LG---_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LD_1RF0LD_0LE1LA_1RC0LA_0RG---_1RD1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A A [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2255_10 : ~halts (TM_from_str "1RB0LA_0LC1RD_1LF1LD_0LE0RG_0RB---_1LA1LF_0RD0RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2255_11 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LE1RD_0RC1RF_1LA1RB_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LE_1RE1LD_0LC1LF_1RA1LB_1RB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2255_12 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LE1RD_0RC1RF_1LA1RB_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LE_1RE1LD_0LC1LF_1RA1LB_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2255_13 : ~halts (TM_from_str "1RB0LA_0LC1RF_1LA1RD_0RE0RC_1LF0RG_1LA0RC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LF_1RA1LD_0LE0LC_1RF0LG_1RA0LC_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2255_14 : ~halts (TM_from_str "1RB0LA_0LC1RF_1LA1RD_0RE0RC_1LF0RG_1LA1LC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LF_1RA1LD_0LE0LC_1RF0LG_1RA1RC_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2255_15 : ~halts (TM_from_str "1RB0LA_0LC1RF_1RA1RD_1LE0RD_1LA1LF_1RG1RC_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LF_1LA1LD_1RE0LD_1RA1RF_1LG1LC_---1RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A A [1] [0] [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2255_16 : ~halts (TM_from_str "1RB0LA_0LC1RG_0RE1RD_0LD1RE_1LF0RE_1LA1LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LG_0LE1LD_0RD1LE_1RF0LE_1RA1RC_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A A [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2255_17 : ~halts (TM_from_str "1RB0LA_0LC1RG_1LE1RD_0RC1RF_1LA0RA_1LB0RE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LG_1RE1LD_0LC1LF_1RA0LA_1RB0LE_---1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2255_18 : ~halts (TM_from_str "1RB0LA_0LC1RG_1LE1RD_0RC1RF_1LA0RA_1RB0RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LG_1RE1LD_0LC1LF_1RA0LA_1LB0LE_---0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2255_19 : ~halts (TM_from_str "1RB0LA_0LC1RG_1LE1RD_0RC1RF_1LA0RA_1RB0RE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LG_1RE1LD_0LC1LF_1RA0LA_1LB0LE_---1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2255_20 : ~halts (TM_from_str "1RB0LA_0RC---_0LD0RF_1RE0LD_0RF1LD_1RG1RA_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_0RD0LF_1LE0RD_0LF1RD_1LG1LA_1RE0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F D [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2255_21 : ~halts (TM_from_str "1RB0LA_0RC---_0LD0RG_0RE0LD_1LF0RA_1RC1LC_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_0RD0LG_0LE0RD_1RF0LA_1LC1RC_1LE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G D [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2255_22 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RD_1LA1RE_1RF0RG_0RC0LD_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1RD1LD_1RA1LE_1LF0LG_0LC0RD_0LE0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2255_23 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RE_1LA0RE_1RG1RF_0LC0RD_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1RD1LE_1RA0LE_1LG1LF_0RC0LD_0LC0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2255_24 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RE_1LA0RE_1RG1RF_0LC0RD_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1RD1LE_1RA0LE_1LG1LF_0RC0LD_0LC0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
