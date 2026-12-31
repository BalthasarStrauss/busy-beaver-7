(* BEC7_2224.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2224) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2224_00 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LF_0LE0RF_1RA1LD_1RG0LC_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RF_0RE0LF_1LA1RD_1LG0RC_0LD1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2224_01 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LF_0LE0RF_1RA1RC_1RG0LC_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RF_0RE0LF_1LA1LC_1LG0RC_0LD1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2224_02 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RD_1LE1RF_0LF0LF_1RB0RG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LD_1RE1LF_0RF0RF_1LB0LG_0RE0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2224_03 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RD_1LE1RF_1RB0LE_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LD_1RE1LF_1LB0RE_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2224_04 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RD_1LE1RF_1RB0LE_1RB0RG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LD_1RE1LF_1LB0RE_1LB0LG_0LA0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2224_05 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RD_1LE1RG_0RF0LE_0LA0RA_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LD_1RE1LG_0LF0RE_0RA0LA_1LB0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2224_06 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RD_1LE1RG_0RF0LE_0LG0RA_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LD_1RE1LG_0LF0RE_0RG0LA_1LB0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2224_07 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RD_1LE1RG_1RF0LE_0LG0RA_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LD_1RE1LG_1LF0RE_0RG0LA_1LB0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2224_08 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RD_1LE1RG_1RF0LE_0RC0RA_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LD_1RE1LG_1LF0RE_0LC0LA_1LB0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0110 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2224_10 : ~halts (TM_from_str "1RB---_0RC0LE_0LD1RE_1LE0RA_1LG1RF_1RB0RD_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0RD1LE_1RE0LA_1RG1LF_1LB0LD_1LB0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2224_11 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0RG_1LE1RB_0RF1LD_0LD1RF_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1RD0LG_1RE1LB_0LF1RD_0RD1LF_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F D [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2224_12 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0RG_1LE1RB_0RF1LD_0RC1RF_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1RD0LG_1RE1LB_0LF1RD_0LC1LF_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F D [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2224_13 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RE_0LC0RA_1LF1RG_1RB0LF_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LE_0RC0LA_1RF1LG_1LB0RF_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2224_14 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0RE_1LB1RC_0RF0LG_1LC1RA_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0LE_1RB1LC_0LF0RG_1RC1LA_1RE0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C G [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2224_20 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RG_0RE1LB_1RC1RE_0LB0LB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LG_0LE1RB_1LC1LE_0RB0RB_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2224_22 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RF_1LE0RA_0LF0LE_0RA1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LF_1RE0LA_0RF0RE_0LA1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2224_23 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RF_1LE0RA_0LF0LE_0RG1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LF_1RE0LA_0RF0RE_0LG1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2224_24 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RF_1LE0RA_0RF0LE_0LA1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LF_1RE0LA_0LF0RE_0RA1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
