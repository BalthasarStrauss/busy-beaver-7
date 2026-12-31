(* BEC7_2189.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2189) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2189_00 : ~halts (TM_from_str "1RB0RA_1RC0RA_0LD1LG_1RA0LE_1LB1LF_0LB---_0RD1LC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2189_01 : ~halts (TM_from_str "1RB0RA_1RC0RA_0LD1LG_1RA1LE_1LF1RF_1LC0LD_---0RD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2189_03 : ~halts (TM_from_str "1RB0RA_1RC0RG_0LD0RA_1LG0LE_---1LF_0LC1LF_0LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2189_04 : ~halts (TM_from_str "1RB0RA_1RC1LC_0LD1LG_1RE0LD_1RF1LB_0LC0RA_---1LD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=11 *)
Lemma bec7_2189_05 : ~halts (TM_from_str "1RB0RA_1RC1LE_1RD1RA_1LB1LD_---0LF_0LG1RF_1RD1LD") c0.
Proof. solve_becpos7_vm 5000%N 6%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2189_06 : ~halts (TM_from_str "1RB0RA_1RC1LF_0LD0RA_1LE1LD_1RB---_1LB1RG_1LF0LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2189_07 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LD0LE_1RA1LC_1LF1LG_1RE---_0LB0LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2189_09 : ~halts (TM_from_str "1RB0RB_0LC0RA_1LA1LD_1LE---_0LB1LF_1LG0LB_1RA1LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2189_10 : ~halts (TM_from_str "1RB0RB_0LC0RA_1RE1LD_1LC0LG_---1RF_1RB0RA_0LD1RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2189_11 : ~halts (TM_from_str "1RB0RB_0LC1RE_0LD1LC_1RE0LF_1RB1LA_1LA0LG_1LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2189_12 : ~halts (TM_from_str "1RB0RB_0LC1RF_1LF0LD_0LE1LD_1RF0LG_1RA1LG_---0RA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=010 *)
Lemma bec7_2189_13 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RA1LD_1LE0LG_1LC---_1RA1LA_0LA0LC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E F [1] [1] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2189_14 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD1RF_1LE1RF_1RB0LE_---1RA_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0LG_1RD1LF_1RE1LF_1LB0RE_---1LA_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2189_16 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LD1LC_1RE0LF_1RA0RA_0LG0LE_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2189_17 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LD1LC_1RE1LF_1RA0LD_0LG0LA_1RD---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2189_18 : ~halts (TM_from_str "1RB0RB_1LC0RD_0LF1LA_0RB1RE_0RB1RG_0LC1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LD_0RF1RA_0LB1LE_0LB1LG_0RC1RB_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2189_19 : ~halts (TM_from_str "1RB0RB_1LC1LB_1RF0LD_0LE1LA_0LC---_1LG1RG_1LC0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2189_20 : ~halts (TM_from_str "1RB0RB_1LC1RA_0RF1LD_1LE1RG_1LF1LD_1RA0RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0LF1RD_1RE1LG_1RF1RD_1LA0LG_---0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2189_21 : ~halts (TM_from_str "1RB0RB_1LC1RA_0RG1LD_0LE1RE_0LF0LE_1RC0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0LG1RD_0RE1LE_0RF0RE_1LC0LA_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat A E [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2189_22 : ~halts (TM_from_str "1RB0RB_1RC0RF_1LD1RE_1RB1LC_0RG0LD_1RA1RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LF_1RD1LE_1LB1RC_0LG0RD_1LA1LA_0RF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2189_23 : ~halts (TM_from_str "1RB0RC_0LA0RB_1LD0LG_0LE1LF_1RA1LD_1LC1LC_0LC---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D B [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2189_24 : ~halts (TM_from_str "1RB0RC_0LB1RC_1RD1LA_1LE0LA_---1LF_1LG0LF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB1LC_1LD1RA_1RE0RA_---1RF_1RG0RF_0LA0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
