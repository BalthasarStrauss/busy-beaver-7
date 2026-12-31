(* BEC7_2273.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2273) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2273_03 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RF1LD_1LE1RG_0LB0LE_---1RC_1RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LF1RD_1RE1LG_0RB0RE_---1LC_1LD0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2273_04 : ~halts (TM_from_str "1RB0LA_1LC0RA_1LF1LD_1LE1RG_0LB0LE_0RD---_1RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_1RF1RD_1RE1LG_0RB0RE_0LD---_1LD0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2273_05 : ~halts (TM_from_str "1RB0LA_1LC0RA_1RC1LD_1LE1RF_0LB0LG_1RD0RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_1LC1RD_1RE1LF_0RB0RG_1LD0LD_---0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2273_06 : ~halts (TM_from_str "1RB0LA_1LC0RA_1RF1LD_1LE1RF_0LB0LG_1RD0RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_1LF1RD_1RE1LF_0RB0RG_1LD0LD_---0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2273_07 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LD0RD_0RF1LE_1LA0LF_1RG0LC_---1RA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2273_08 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LD0RD_0RF1LE_1LA0LG_1RF1RA_---0LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2273_09 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LD1LA_0RE1LE_1RF0LG_0RB1RA_---0LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A B [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2273_10 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LD1LA_0RE1LF_1RE1RA_0RB1LG_---0LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2273_11 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LD1LA_0RE1LF_1RE1RA_0RB1LG_---1LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2273_12 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LD1LA_0RE1LF_1RE1RA_1LA0LG_---0LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2273_13 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LD1LA_1RE0LC_0RF0RD_1LF1LG_1RE---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2273_14 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LD1LC_1RA1LE_---1LF_0RA0LG_---0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2273_15 : ~halts (TM_from_str "1RB0LA_1LC0RB_1LE1LD_0RB1RF_1RD1RG_---1RE_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LB_1RE1RD_0LB1LF_1LD1LG_---1LE_0RB1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2273_16 : ~halts (TM_from_str "1RB0LA_1LC0RB_1LE1LD_0RB1RF_1RD1RG_---1RE_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LB_1RE1RD_0LB1LF_1LD1LG_---1LE_1RG1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2273_17 : ~halts (TM_from_str "1RB0LA_1LC0RB_1LF0LD_0RE1RA_0RB1RG_1RE0LA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LB_1RF0RD_0LE1LA_0LB1LG_1LE0RA_---1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat E A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2273_18 : ~halts (TM_from_str "1RB0LA_1LC0RB_1RD1LA_---0RE_0LF0RA_1LG0LA_1LD1LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2273_19 : ~halts (TM_from_str "1RB0LA_1LC0RB_1RD1LA_---0RE_0LF1LA_1LG0LA_1LD1LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2273_20 : ~halts (TM_from_str "1RB0LA_1LC0RB_1RD1LA_---1RE_1RF0LA_0LG0RD_0LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2273_21 : ~halts (TM_from_str "1RB0LA_1LC0RB_1RD1LA_---1RE_1RF0RG_0LG0RD_0LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2273_22 : ~halts (TM_from_str "1RB0LA_1LC0RB_1RD1LA_---1RE_1RF1RC_0LG0RD_0LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2273_23 : ~halts (TM_from_str "1RB0LA_1LC0RB_1RD1LA_0LF0RE_0LE0RF_1LG0LA_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2273_24 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RD_1RF---_1LA0RG_0LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0LD_1LF---_1RA0LG_0RD1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.
