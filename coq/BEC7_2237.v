(* BEC7_2237.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2237) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2237_02 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LB0LD_1RA0RF_1RB1RC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_1RB0RD_1LA0LF_1LB1LC_0RE0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2237_03 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LB0LD_1RA0RF_1RB1RC_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_1RB0RD_1LA0LF_1LB1LC_0RE0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2237_04 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LB0LD_1RB0RF_1RB1RC_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_1RB0RD_1LB0LF_1LB1LC_0RC0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2237_05 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LB0LD_1RF0RF_1RB1RC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_1RB0RD_1LF0LF_1LB1LC_0RE0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2237_06 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LB1RG_1RB0RF_1RB1RC_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_1RB1LG_1LB0LF_1LB1LC_0RC0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2237_07 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0RD_1LA1LE_1LB0LD_0LD1RC_1LF0RF") c0.
Proof. solve_becpos7_vm 5000%N 2%nat C C [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2237_09 : ~halts (TM_from_str "1RB---_1LC1LB_1LF1LD_0LE0RF_1LC0LD_1RG1LA_1RE0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2237_19 : ~halts (TM_from_str "1RB---_1LC1LD_1LB1LA_0RE0LE_1RF1LE_0RG0LD_0RG0RC") c0.
Proof. solve_becpos7_vm 5000%N 1%nat E G [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2237_20 : ~halts (TM_from_str "1RB---_1LC1LD_1LB1LA_0RG0LE_1RF1LE_0RF0LD_0RC1LE") c0.
Proof. solve_becpos7_vm 5000%N 1%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2237_21 : ~halts (TM_from_str "1RB---_1LC1LD_1LB1LA_0RG0LE_1RF1LE_0RF0LD_0RC1RE") c0.
Proof. solve_becpos7_vm 5000%N 1%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2237_22 : ~halts (TM_from_str "1RB---_1LC1LD_1LB1LA_1RF0LE_1RF1LE_0RG0LD_0RG0RC") c0.
Proof. solve_becpos7_vm 5000%N 1%nat E G [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
