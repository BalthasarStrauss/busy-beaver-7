(* BEC7_2205.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2205) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2205_00 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RE0LD_1LB0LC_0LF0RA_1RA0RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1LE0RD_1RB0RC_0RF0LA_1LA0LG_---1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2205_01 : ~halts (TM_from_str "1RB1LF_1LC0RF_---0LD_1RE0LA_1LA1RD_0RG1RC_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LF_---0RD_1LE0RA_1RA1LD_0LG1LC_1LD0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E F [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2205_03 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RB0LD_0RE0LG_1RF1LG_---0RB_1LE0LE") c0.
Proof. solve_becpos7_vm 5000%N 2%nat G A [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2205_04 : ~halts (TM_from_str "1RB1LF_1RC---_0LC0RD_1RE0RD_0LA1LF_1LG1LE_0LE0LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2205_05 : ~halts (TM_from_str "1RB1LF_1RC---_0LD0RD_1RE0RD_0LA1LF_1LG1LE_0LE0LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1100 *)
Lemma bec7_2205_06 : ~halts (TM_from_str "1RB1LF_1RC0LC_1LD0RC_0LA1LE_1LA0LB_---1LG_0RE0RB") c0.
Proof. solve_becpos7_vm 5000%N 6%nat A C [1] [0] [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2205_07 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD0RD_1LE0RD_0LA1LE_---1LG_1LE0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2205_08 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD0RG_1LE0LB_0LA0RF_---1LD_1LE0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2205_09 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0RC_1RE---_0LA1LB_1LG1RG_1LE0LA") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E C [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2205_10 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0RG_0LE0LG_---0LF_1LA1LD_0LC0RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=01 *)
Lemma bec7_2205_12 : ~halts (TM_from_str "1RB1LF_1RC0RF_1LD1RB_1LE0LD_0LF0LG_1RA0RB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LF_1RD1LB_1RE0RD_0RF0RG_1LA0LB_---1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2205_13 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD1RB_0RE1RD_1LF1RG_0LA0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD1LB_0LE1LD_1RF1LG_0RA0RF_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat C F [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2205_14 : ~halts (TM_from_str "1RB1LF_1RC1LC_0RD1LG_0LE1RF_0LA0RC_1LC0LE_0LB---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B D [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2205_16 : ~halts (TM_from_str "1RB1LF_1RC1LD_1RD0RC_0LE1LG_---1LA_0LA1RE_0LD1RE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2205_17 : ~halts (TM_from_str "1RB1LF_1RC1LE_1LD0RC_0LA0RE_---1LC_0LB1LG_1RD0LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2205_18 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LC0LD_0LA1LA_0RB0RE_1LG0RC_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LE_1RC0RD_0RA1RA_0LB0LE_1RG0LC_---1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2205_19 : ~halts (TM_from_str "1RB1LG_0LC0RA_1RD1LB_1RE---_1RF0RD_1LG0RB_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LA_1LD1RB_1LE---_1LF0LD_1RG0LB_0RB0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat F G [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2205_20 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RE1LD_1LA1LE_0LF---_1RA0LC_0RC1RF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2205_21 : ~halts (TM_from_str "1RB1LG_0LC0RB_1LD1LA_0RF1LE_1LF---_1RA0LD_0LF1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2205_22 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0RB1LE_0LF---_1LG0LA_1LA1RF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2205_24 : ~halts (TM_from_str "1RB1LG_0LC1LE_1RE0LD_0LB0RF_1RF1LD_0RA---_1RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D G [1] [0] [0;0;0] [0;1;1] [1;0;1] [0;1;1] 15000%N. Qed.
