(* BEC7_2248.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2248) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2248_01 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RF_1LE0LB_1RD0LF_0RB0LE_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LF_1RE0RB_1LD0RF_0LB0RE_0RG1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0011 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2248_11 : ~halts (TM_from_str "1RB---_1RC1LC_0LD0RG_1RF1LE_1LF0LE_0LA1LD_1RC1RB") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E B [1] [1] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2248_12 : ~halts (TM_from_str "1RB---_1RC1LC_1RD1LG_1LE0RD_0LB0LF_1LA0RA_1LE0LE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=01 *)
Lemma bec7_2248_13 : ~halts (TM_from_str "1RB---_1RC1LD_0LD1LC_1LE0LB_1RF1LD_0RG0RF_1RA1LD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2248_14 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RG_1RE0LD_1LB0RF_1RA0RE_0LG1LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2248_16 : ~halts (TM_from_str "1RB---_1RC1LD_1LD0LC_1LG1RE_0LG0RF_0RE0RA_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RD0RC_1RG1LE_0RG0LF_0LE0LA_0LD0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C C [1] [0] [1;1;0;0] [0;1;0;0] [1;0;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2248_17 : ~halts (TM_from_str "1RB---_1RC1LD_1LD0LG_1LG1RE_0LG0RF_0RE0RA_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RD0RG_1RG1LE_0RG0LF_0LE0LA_0LD0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C C [1] [0] [1;1;0;0] [0;1;0;0] [1;0;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2248_21 : ~halts (TM_from_str "1RB---_1RC1LD_1RD1RG_1RE0RE_1LF0LE_0LD1LB_0LA0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D G [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2248_23 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RD_0LD1LE_1RF0LE_1LB0RG_1RA0RF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1100 *)
Lemma bec7_2248_24 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RF_1LF0LB_1LD0LE_0LA1LG_0RC1LC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F F [1] [0] [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] 15000%N. Qed.
