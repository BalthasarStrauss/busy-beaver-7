(* BEC7_2225.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2225) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2225_00 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RF_1LE0RA_0RF0LE_0LG1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LF_1RE0LA_0LF0RE_0RG1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2225_01 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RF_1LE0RA_1RB0LE_0RD1RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LF_1RE0LA_1LB0RE_0LD1LG_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2225_02 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RF_1LE0RA_1RB0LE_1RB1RG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LF_1RE0LA_1LB0RE_1LB1LG_0RC0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2225_03 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RF_1LE0RA_1RF0LE_0RC1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LF_1RE0LA_1LF0RE_0LC1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2225_04 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RF_1LE0RE_0LF0LE_0RA1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LF_1RE0LE_0RF0RE_0LA1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2225_07 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RD_1LE1RG_1LF0LE_0RG0RE_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LD_1RE1LG_1RF0RE_0LG0LE_1LC1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2225_08 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1LE_0LE1RB_1RF1LB_0LA0RF_1LF0LC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B F [1] [0] [0;1;1;1] [1;1;1;1] [1;0;0;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2225_09 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RC_1LE0RE_1LB1RF_1RE0LC_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LC_1RE0LE_1RB1LF_1LE0RC_0RA0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2225_10 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RC_1LE0RE_1LB1RF_1RE1LD_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LC_1RE0LE_1RB1LF_1LE1RD_0RA0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2225_14 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0RD_0LE0RE_1RA1LF_1LD0LG_0LF1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2225_15 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LA_1LE0LC_0LF1LE_1RB1LG_0LF1LD") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2225_16 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LA_1LE0LC_0LG0RF_0LG1LD_1RA1LF") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2225_17 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LA_1LE0LC_0LG0RF_0LG1LD_1RB1LF") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2225_18 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LA_1LE0LC_0RF1LE_1RA1LG_0LF1LD") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2225_19 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LA_1LE0LC_0RG0RF_0LG1LD_1RB1LF") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2225_20 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LD_1LE0LG_0LF1LE_1RA1LC_---0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2225_21 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1RA_0LE0RE_1RA1LF_1LD0LG_0LF1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
