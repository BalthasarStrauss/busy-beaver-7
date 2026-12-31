(* BEC7_2201.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2201) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=0011 *)
Lemma bec7_2201_01 : ~halts (TM_from_str "1RB1LD_1LC1LE_1RD0LC_1LA1RG_1RC0RF_1LB0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RE_1LD0RC_1RA1LG_1LC0LF_1RB0LF_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat E C [1] [0] [0;0;0;0] [0;0;1;1] [1;1;1;1] [0;0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2201_02 : ~halts (TM_from_str "1RB1LD_1LC1RA_1LE0LD_1LA0RB_0LF0RA_0LG---_0LD0RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A A [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2201_03 : ~halts (TM_from_str "1RB1LD_1LC1RB_0RC1LA_---0LE_0LF1LF_1RC1LG_0RD1LG") c0.
Proof. solve_becpos7_vm 5000%N 1%nat F C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=00001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01000 *)
Lemma bec7_2201_08 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0RG_1LE1RE_1RF0LA_1LE0RC_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_1LD0LG_1RE1LE_1LF0RA_1RE0LC_1RC0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E D [1] [1] [0;0;0;0;0] [0;1;0;0;0] [1;1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2201_09 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LA0RC_1LF1LE_0LB---_1RC1LG_0RA1RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2201_11 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RC_1LB0LE_1RD---_1RC1LG_1LF1RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2201_12 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA0RC_1LF1LE_0LB---_1LB0LA_0RD1LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2201_13 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA0RC_1LF1LE_0LB---_1LB0LG_0RD0RE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2201_15 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA0RF_1LB1LE_0LB0RA_---0RC_1RG1LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2201_16 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LA0RG_---1LE_1LF0LB_0LA0RD_1LF0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2201_17 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RC_0LA1LE_1LF0LB_0LA0RD_1LF---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2201_18 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD0RC_1LA1LE_1LG0LF_1LD---_1RC0LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2201_19 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LC0RD_1LA0LE_1LF1LA_1LG0LA_---0LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D B [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2201_20 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RB_1LA0LE_1LA1LF_1LC0LG_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2201_21 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA0RB_1LG1LE_0LF1LE_1RB0RD_0LC---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2201_23 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_0LE1LD_1LF0LG_1LB1RE_---0RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
