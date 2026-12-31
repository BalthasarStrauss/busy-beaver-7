(* BEC7_2204.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2204) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2204_00 : ~halts (TM_from_str "1RB1LF_0LB0RC_1LD0RC_0LE1LD_1RA1LA_1RD0LG_---0LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2204_02 : ~halts (TM_from_str "1RB1LF_0LC0RA_1LG1LD_1LE---_1RA0RD_0RB0LF_0LE1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2204_03 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RA1LD_1LE0LG_0LF0LA_1LA0LA_0RE---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2204_04 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RE0RD_1LA1LC_0RF0LE_1LG0LA_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2204_05 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LG1RD_0RE0RB_1LE0LF_1LA1LB_0RE---") c0.
Proof. solve_becpos7_vm 5000%N 1%nat A D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2204_06 : ~halts (TM_from_str "1RB1LF_0LC1LA_1RD1LB_1RE---_1LB0RE_1RG0LG_0LE1LC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2204_07 : ~halts (TM_from_str "1RB1LF_0LC1LA_1RD1LB_1RE1LC_1LB0RE_0RD0LG_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2204_08 : ~halts (TM_from_str "1RB1LF_0LC1RA_1RD1LD_0RB1LE_0LF---_1LG0RB_1LA0LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat A A [1] [1] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2204_11 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD---_1LE1RB_0RF1LD_0RG1RF_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD---_1RE1LB_0LF1RD_0LG1LF_0RB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F D [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2204_12 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LC0LD_0RE1LE_0LF0RG_1LA0RD_---0LD") c0.
Proof. solve_becpos7_vm 5000%N 1%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2204_13 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_0LE---_0LF1LA_1RG0LG_1LF1LC") c0.
Proof. solve_becpos7_vm 5000%N 2%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=001 *)
Lemma bec7_2204_14 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD---_1LA0LD_1RF1RG_1LD0RG_1LD1RB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F B [1] [1] [1;0;1] [0;0;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=11 *)
Lemma bec7_2204_20 : ~halts (TM_from_str "1RB1LF_1LC---_1LD1LB_0RE0RA_0RE1RD_1LG0LF_1RE1RA") c0.
Proof. solve_becpos7_vm 5000%N 2%nat F E [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2204_22 : ~halts (TM_from_str "1RB1LF_1LC0LF_---1LD_1LE0LD_0RF0RA_0LB1RG_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RF_---1RD_1RE0RD_0LF0LA_0RB1LG_0RE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2204_23 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD0RD_1RA1LE_0RA1LF_1LC0LG_---0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2204_24 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LG0LD_0RE0LC_0RA1RE_1RG---_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RG0RD_0LE0RC_0LA1LE_1LG---_1RD1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
