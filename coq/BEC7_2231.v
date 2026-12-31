(* BEC7_2231.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2231) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2231_00 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RG_1RE0LF_0RF1LE_1RC0LD_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD0LG_1LE0RF_0LF1RE_1LC0RD_0LA0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F F [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2231_01 : ~halts (TM_from_str "1RB---_1LB0LC_1LD0LC_0RE1RF_1LB1RF_1RG1RD_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_1RD0RC_0LE1LF_1RB1LF_1LG1LD_0LD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2231_05 : ~halts (TM_from_str "1RB---_1LB1LC_0RD0LD_1RF1RE_0LC1RD_1LB0RG_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_0LD0RD_1LF1LE_0RC1LD_1RB0LG_1LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2231_06 : ~halts (TM_from_str "1RB---_1LB1LC_0RD0LF_1LF1RE_1RG0LC_1LE0LA_1LC0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2231_07 : ~halts (TM_from_str "1RB---_1LB1LC_0RD0LF_1RE1RD_1LB0RG_1RB0LF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_0LD0RF_1LE1LD_1RB0LG_1LB0RF_1LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2231_08 : ~halts (TM_from_str "1RB---_1LB1LC_0RD0LF_1RE1RD_1LB0RG_1RE0LF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_0LD0RF_1LE1LD_1RB0LG_1LE0RF_1LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2231_11 : ~halts (TM_from_str "1RB---_1LB1LC_1LD1LG_1LE1RC_0RF1RE_1RA0RE_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_1RD1RG_1RE1LC_0LF1LE_1LA0LE_1RD0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E G [1] [0] [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2231_12 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0LA_0RE0RD_1LE0LF_1RG1LF_0LB0RE") c0.
Proof. solve_becpos7_vm 5000%N 1%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2231_13 : ~halts (TM_from_str "1RB---_1LB1LC_1RD1LF_0RE1RD_1RA0RD_1LG0LF_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_1LD1RF_0LE1LD_1LA0LD_1RG0RF_1RD0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D F [1] [0] [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2231_14 : ~halts (TM_from_str "1RB---_1LB1LC_1RD1LF_0RE1RD_1RA0RD_1LG0LF_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_1LD1RF_0LE1LD_1LA0LD_1RG0RF_1RD1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D F [1] [0] [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2231_15 : ~halts (TM_from_str "1RB---_1LB1RC_1RB1LD_1LC0LE_0RF0LD_1RF0RG_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_1LB1RD_1RC0RE_0LF0RD_1LF0LG_1LA0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2231_16 : ~halts (TM_from_str "1RB---_1LB1RC_1RB1LD_1LC0LE_0RF0LD_1RF0RG_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_1LB1RD_1RC0RE_0LF0RD_1LF0LG_1LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2231_19 : ~halts (TM_from_str "1RB---_1LC0LA_0RD0LC_1LB1LE_1RF1LG_0LD1RE_0LG0RF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2231_20 : ~halts (TM_from_str "1RB---_1LC0LA_1LD0LC_1RE1LB_0LD0RF_1RG0RF_1LC1RE") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C F [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2231_22 : ~halts (TM_from_str "1RB---_1LC0LB_1LE0LD_1RE0RD_1RF1LG_0LE0RD_1LB1LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E D [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=001 *)
Lemma bec7_2231_23 : ~halts (TM_from_str "1RB---_1LC0LB_1RE1LD_1LB0RG_1RA0RF_1RD1RG_1LB1RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D E [1] [1] [1;0;1] [0;0;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2231_24 : ~halts (TM_from_str "1RB---_1LC0LB_1RE1LD_1LC0LG_1RB0RF_1RC1LG_0RE0LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
