(* BEC7_2272.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2272) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2272_00 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA1RG_---0RF_1RC0RG_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA1LG_---0LF_1LC0LG_1RA0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2272_01 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA1RG_---1RF_1RB0RF_1LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA1LG_---1LF_1LB0LF_1RD1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2272_02 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA1RG_---1RF_1RB0RF_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA1LG_---1LF_1LB0LF_1LD0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2272_03 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA1RG_---1RF_1RB0RF_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA1LG_---1LF_1LB0LF_1LD0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2272_04 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA1RG_---1RF_1RB0RF_1RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA1LG_---1LF_1LB0LF_1LD1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2272_05 : ~halts (TM_from_str "1RB0LA_0RC1RG_1RD0RG_1LE1RB_1RB1LF_0LA---_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1LD0LG_1RE1LB_1LB1RF_0RA---_0LF0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat F A [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2272_06 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD0RE_1LA0RC_0RF1RF_1LD1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD0LE_1RA0LC_0LF1LF_1RD1LG_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat E A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2272_07 : ~halts (TM_from_str "1RB0LA_1LB0LC_0RD0RC_1RE0LE_0LF1RC_1LA1RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB0RC_0LD0LC_1LE0RE_0RF1LC_1RA1LG_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2272_08 : ~halts (TM_from_str "1RB0LA_1LB0LC_1LA0RD_0RE0LG_1LC1RF_1RD0RC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB0RC_1RA0LD_0LE0RG_1RC1LF_1LD0LC_---1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2272_09 : ~halts (TM_from_str "1RB0LA_1LB0LC_1LD0RG_1LE1LF_1RF1LA_---1RC_1RB0RB") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C B [0] [1] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2272_10 : ~halts (TM_from_str "1RB0LA_1LB1LC_0RD0LA_1RE1RD_1LB0RF_---0RG_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB1RC_0LD0RA_1LE1LD_1RB0LF_---0LG_1LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2272_11 : ~halts (TM_from_str "1RB0LA_1LB1RC_1RF1LD_1LC0LE_1RA0LC_0RG0RF_1RA---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2272_12 : ~halts (TM_from_str "1RB0LA_1LC---_0LE0LD_0RE1RG_1RF0RG_1LF1RD_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_0RE0RD_0LE1LG_1LF0LG_1RF1LD_1RA0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2272_13 : ~halts (TM_from_str "1RB0LA_1LC---_0LE0LD_0RE1RG_1RF0RG_1RG1RD_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_0RE0RD_0LE1LG_1LF0LG_1LG1LD_1RA0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2272_14 : ~halts (TM_from_str "1RB0LA_1LC---_0RD0LC_1RE0RF_1RF1RC_1LA0RG_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_0LD0RC_1LE0LF_1LF1LC_1RA0LG_0RD0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2272_15 : ~halts (TM_from_str "1RB0LA_1LC---_0RD0LC_1RE0RF_1RF1RC_1LA0RG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_0LD0RC_1LE0LF_1LF1LC_1RA0LG_0RD1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2272_16 : ~halts (TM_from_str "1RB0LA_1LC---_0RF1LD_0LE0LA_0RC1LA_0RG1RF_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_0LF1RD_0RE0RA_0LC1RA_0LG1LF_0RA0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=01 *)
Lemma bec7_2272_17 : ~halts (TM_from_str "1RB0LA_1LC---_1RD0LC_1LE0RD_1RF1LC_1RG1RF_1RD1RA") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C D [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2272_18 : ~halts (TM_from_str "1RB0LA_1LC0LA_0RC1LD_0RE0LG_1RF1RE_1LG0RC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RA_0LC1RD_0LE0RG_1LF1LE_1RG0LC_---1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2272_19 : ~halts (TM_from_str "1RB0LA_1LC0LA_0RE1LD_0RE0LG_1RF1RE_1LG0RC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RA_0LE1RD_0LE0RG_1LF1LE_1RG0LC_---1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2272_20 : ~halts (TM_from_str "1RB0LA_1LC0LA_1LD1RC_1LB1RE_1RG0RF_0RB1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RA_1RD1LC_1RB1LE_1LG0LF_0LB1RG_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C A [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2272_21 : ~halts (TM_from_str "1RB0LA_1LC0LA_1LD1RC_1LB1RE_1RG0RF_0RB1RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RA_1RD1LC_1RB1LE_1LG0LF_0LB1LE_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C A [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=000001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2272_23 : ~halts (TM_from_str "1RB0LA_1LC0LD_1RE1LD_0LB0RA_---1RF_1RG0RC_0RC1RB") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D B [1] [1] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2272_24 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LA1RD_1RE0RB_0RD1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RE_1RA1LD_1LE0LB_0LD1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
