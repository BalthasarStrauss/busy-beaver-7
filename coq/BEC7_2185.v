(* BEC7_2185.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2185) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2185_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_---0RD_1LA1LD_1LA0RE_0LD1LG_1LD0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2185_02 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LA0LD_0RD1RE_1LA0RE_1LG0LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0RA0RD_0LD1LE_1RA0LE_1RG0RA_1RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2185_05 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RC_0LA1LE_0LG0LA_0LB0RF_0RC1LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G C [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2185_08 : ~halts (TM_from_str "1RB0LF_1RC1LG_1RD0RC_1RE1RA_0LA1LB_---1LD_1LE0LA") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E C [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2185_10 : ~halts (TM_from_str "1RB0LG_0LC0RB_0RA1LD_1LE0LB_0LF1LD_1LA1RF_1RB---") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E B [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2185_11 : ~halts (TM_from_str "1RB0LG_0LC0RB_1RA1LD_1LE1LF_1LA0RE_0LA---_0RD1LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G B [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2185_12 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RE0LD_0RE---_1RF1RA_1LA0RB_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_1LE0RD_0LE---_1LF1LA_1RA0LB_1RF0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2185_13 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RE1LD_1LA0RB_1RD1RF_0RD---_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_1LE1RD_1RA0LB_1LD1LF_0LD---_1LB0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2185_14 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RF1LD_0LE1LA_1LB0RE_1RE---_---0LE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=1 d1=101 *)
Lemma bec7_2185_15 : ~halts (TM_from_str "1RB0LG_0RC1LB_0RD0LD_1LE1LD_0RE1RF_1LA0RF_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 7%nat B F [1] [0] [0;0;0] [1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2185_16 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD1LA_0LB0RD_1LF1LC_0RA0LD_1LA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=1 d1=101 *)
Lemma bec7_2185_17 : ~halts (TM_from_str "1RB0LG_0RC1LF_1RD0LG_1LE0RD_1RF1RE_1LB1LF_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 7%nat F D [1] [0] [0;0;0] [1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2185_19 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LB1RD_1RE0RF_1LF---_1LA0RF_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LF_1RB1LD_1LE0LF_1RF---_1RA0LF_1RG0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2185_20 : ~halts (TM_from_str "1RB0LG_1LC0LA_1RD1LD_1LE0RF_1LB0LC_0LE1RC_0RF---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2185_21 : ~halts (TM_from_str "1RB0LG_1LC0LA_1RD1LD_1LE0RF_1LB0LC_0LE1RC_1LB---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=011 *)
Lemma bec7_2185_23 : ~halts (TM_from_str "1RB0LG_1LC0LG_1RD1LB_0RF0RE_---0RC_0LA0LD_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RG_1LD1RB_0LF0LE_---0LC_0RA0RD_1RF0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat C F [0] [1] [0;0;1] [0;1;1] [0;1;0] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2185_24 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LF0RD_1RF1LE_1LC0LA_1RA1LD_1RC---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
