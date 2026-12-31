(* BEC7_2172.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2172) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2172_02 : ~halts (TM_from_str "1RB---_1LC0RG_0RD0LC_1LB1RE_1RA0RF_1LA0LA_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LD0RC_1RB1LE_1LA0LF_1RA0RA_0RE0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G C [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2172_04 : ~halts (TM_from_str "1RB---_1LC0RG_1RC1RD_1LE0RB_0RG0LF_0LD0LE_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LC1LD_1RE0LB_0LG0RF_0RD0RE_0LA1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2172_05 : ~halts (TM_from_str "1RB---_1LC0RG_1RD0LC_1LE1RF_1RA1LB_1RD0LD_0LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LD0RC_1RE1LF_1LA1RB_1LD0RD_0RG1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=100 *)
Lemma bec7_2172_09 : ~halts (TM_from_str "1RB---_1LC1RB_1RE1LD_1LB0LG_0RF0RE_1RD0RG_0LA0LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2172_11 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RE1LG_0LF0RE_0RA1LG_1LC0LA") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C E [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2172_12 : ~halts (TM_from_str "1RB---_1LC1RE_1LG0LD_1LA0LC_1RF1LF_0LG0RB_1RF1LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C E [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2172_14 : ~halts (TM_from_str "1RB---_1LC1RG_1LD1LB_0LE0RF_1RC1RA_0RE1RD_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD1RB_0RE0LF_1LC1LA_0LE1LD_0RE0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2172_15 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0LE_1LE0RG_1LF1RF_1RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_0LD0RE_1RE0LG_1RF1LF_1LC0RF_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2172_16 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0RA_1LE1RG_1RF1LE_1RA0LG_1LF0LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E B [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=00001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=00001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
