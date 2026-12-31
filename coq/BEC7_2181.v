(* BEC7_2181.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2181) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2181_00 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD---_1LE0RD_0LB0RB_1LE1LG_1LE0LA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2181_01 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LD1RF_1LE0RD_0LA---_0LB0RD_0LF1LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat G D [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2181_02 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD0RE_0RE1LF_1LC1RA_1LG1LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1LD0LE_0LE1RF_1RC1LA_1RG1RA_---0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B F [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2181_05 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1RF_1LF1RE_1RD0RE_0RB0LF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA1LF_1RF1LE_1LD0LE_0LB0RF_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2181_06 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0RE_1LB0LD_1RF---_0RF0RB_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0LE_1RB0RD_1LF---_0LF0LB_1RA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat G D [1] [0] [0;0] [1;0] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2181_10 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LC_1RE1RA_1RG0LF_---1LA_1LF1RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2181_11 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RE1LD_1LA0LF_1RB1LG_1RD---_1LE1RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2181_12 : ~halts (TM_from_str "1RB0LE_0LC0RE_0LD1LC_1RA1LF_1LC0RE_---1LG_1RC0LA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2181_15 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RF1LD_1LE0RB_1RB0LA_1RD1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_1LF1RD_1RE0LB_1LB0RA_1LD1LG_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2181_17 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RE1LD_0LB1LA_1RF0LF_1LB0RF_---1LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2181_18 : ~halts (TM_from_str "1RB0LE_0LC1LA_1RC0RD_0RE0LD_0RF0LF_1LG0RF_1LB---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E F [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2181_19 : ~halts (TM_from_str "1RB0LE_0LC1LA_1RC0RD_0RE0RF_0RF0LF_1LG0RF_1LB---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E F [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2181_20 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RE1LD_1LB1LA_1RF0LD_---0RG_1LB0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2181_22 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RF_1LA0RE_1RB0LE_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD1LF_1RA0LE_1LB0RE_---1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2181_23 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD1LA_0LA1LD_1LC0LF_0RB0LG_---0RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=10 *)
