(* BEC7_2244.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2244) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=001 *)
Lemma bec7_2244_00 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RC_1LE1RB_0LA0LF_1LB1LG_1RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1LD0LC_1RE1LB_0RA0RF_1RB1RG_1LC1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [1] [1;0;1] [0;0;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2244_01 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LF_0RE0LD_0LF1RG_1LD1LE_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RF_0LE0RD_0RF1LG_1RD1RE_0LB1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2244_03 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0RG_1RE0RB_1LF1RB_1LC0LF_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1LD0LG_1LE0LB_1RF1LB_1RC0RF_0LC0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E F [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=00001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1100 *)
Lemma bec7_2244_07 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1LG_0LA1LE_0RF1LF_1LC0LF_1RF1RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D B [1] [0] [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_2244_08 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RA_0LE0LD_1RF0LG_1RF0RA_0RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LA_0RE0RD_1LF0RG_1LF0LA_0LB0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2244_09 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0LE_1LC1RA_1LG0LF_1LE1LC_1RB1LF") c0.
Proof. solve_becpos7_vm 5000%N 5%nat G B [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2244_11 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0RB_1LE0LF_0LG0LD_1RD1LG_0LA1LF") c0.
Proof. solve_becpos7_vm 5000%N 2%nat G B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2244_12 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RF_1LE0LD_0RF1LF_0LG1LA_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LF_1RE0RD_0LF1RF_0RG1RA_1LA1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C D [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2244_13 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RF_1LE0LD_1RB1LF_0LG1LA_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LF_1RE0RD_1LB1RF_0RG1RA_1LA1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C D [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2244_14 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RF_1LE0LD_1RB1LF_0LG1LA_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LF_1RE0RD_1LB1RF_0RG1RA_1LE1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C D [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2244_15 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RG_1LA0LE_0LF0LE_1RF0RB_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LG_1RA0RE_0RF0RE_1LF0LB_0RA1RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2244_16 : ~halts (TM_from_str "1RB---_1RC0RC_1RD0LE_1LE1RC_0RF1LD_1RA1RG_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1LD0RE_1RE1LC_0LF1RD_1LA1LG_0LB1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2244_17 : ~halts (TM_from_str "1RB---_1RC0RD_0LD0LE_0RB0RE_1LF1RA_1LG0LF_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0RD0RE_0LB0LE_1RF1LA_1RG0RF_1RC0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C G [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2244_18 : ~halts (TM_from_str "1RB---_1RC0RD_0LD0LF_0RB0RE_1LF1RA_1LG1RA_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0RD0RF_0LB0LE_1RF1LA_1RG1LA_1RC0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C G [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2244_20 : ~halts (TM_from_str "1RB---_1RC0RD_0RD0LE_1LE0RG_1LF1RB_1RD0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0LD0RE_1RE0LG_1RF1LB_1LD0RF_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2244_21 : ~halts (TM_from_str "1RB---_1RC0RD_0RD0LE_1LE0RG_1LF1RF_1RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0LD0RE_1RE0LG_1RF1LF_1LC0RF_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2244_22 : ~halts (TM_from_str "1RB---_1RC0RD_0RD0RA_1RE0RA_1LF1RD_0RG0LF_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0LD0LA_1LE0LA_1RF1LD_0LG0RF_0RE1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2244_23 : ~halts (TM_from_str "1RB---_1RC0RD_0RD0RA_1RE0RE_1LF1RD_0RG0LF_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0LD0LA_1LE0LE_1RF1LD_0LG0RF_0RE1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2244_24 : ~halts (TM_from_str "1RB---_1RC0RD_0RD1LE_1RE0RA_1LF1RD_0RG0LF_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0LD1RE_1LE0LA_1RF1LD_0LG0RF_0RE1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
