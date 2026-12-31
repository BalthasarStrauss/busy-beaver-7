(* BEC7_2215.v — 9 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2215) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2215_00 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LD0LC_1LE0RB_1RE1RF_---0RB_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_1RD0RC_1RE0LB_1LE1LF_---0LB_0LD0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2215_02 : ~halts (TM_from_str "1RB1RG_1RC---_0LC1RD_0LE0RA_1LF1LE_1RA0LC_1LB0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2215_04 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RE_1LF0LE_0LA0LD_0RA1LD_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LE_1RF0RE_0RA0RD_0LA1RD_1LF0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2215_05 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD0RA_0LE1LE_1LF1LE_1RA0LD_---1RB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E B [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2215_08 : ~halts (TM_from_str "1RB1RG_1RC1LF_0RD0LC_1RE0LB_1LB1RF_0LC0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RF_0LD0RC_1LE0RB_1RB1LF_0RC0LA_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
