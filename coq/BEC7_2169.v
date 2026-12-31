(* BEC7_2169.v — 23 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2169) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2169_00 : ~halts (TM_from_str "1RB---_0RC0RD_1LA1LG_1RE0LB_1LF1RD_1LC0LF_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RA1RG_1LE0RB_1RF1LD_1RC0RF_1RC1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat E F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2169_01 : ~halts (TM_from_str "1RB---_1LC0RA_1RD0LC_1RE0RC_0RF1RB_0LB1LG_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LD0RC_1LE0LC_0LF1LB_0RB1RG_0RF0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B C [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=100 *)
Lemma bec7_2169_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LE0LD_1RE1LF_1RA0LB_0LG---_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0RE0RD_1LE1RF_1LA0RB_0RG---_1RC1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [1;1;0] [1;0;0] [1;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0110 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0110 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2169_05 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LD0LC_1LE1LG_0RA---_1RF0RA_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_1RD0RC_1RE1RG_0LA---_1LF0LA_1RD1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0110 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0110 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0110 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=0101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=110 *)
Lemma bec7_2169_13 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0LC_1LE1LC_1LA0RA_---1RA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0RC_1RE1RC_1RA0LA_---1LA_1LE1RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B C [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2169_14 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD0RB_1RA1LE_---1LD_1LC0LF_0LA0RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D B [1] [0] [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)
