(* BEC7_2245.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2245) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2245_03 : ~halts (TM_from_str "1RB---_1RC0RD_0RD1RC_1LE0RG_1LE0LF_1RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0LD1LC_1RE0LG_1RE0RF_1LC0RF_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2245_04 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0RG_0RF0LE_1RB0LD_1RA0RG_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RD0LG_0LF0RE_1LB0RD_1LA0LG_0RB0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G E [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=100 *)
Lemma bec7_2245_05 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RA_1RE0LD_1RF0LC_1LG1LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RD1LA_1LE0RD_1LF0RC_1RG1RG_0RC0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat C D [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=100 *)
Lemma bec7_2245_06 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RA_1RE0LD_1RF1RB_1LG1LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RD1LA_1LE0RD_1LF1LB_1RG1RG_0RC0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat C D [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2245_08 : ~halts (TM_from_str "1RB---_1RC0RE_0RD0LD_1LE1RB_1LF0RG_1RC0LF_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0LD0RD_1RE1LB_1RF0LG_1LC0RF_1LA1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2245_09 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LD_1LF1RB_1LD0RG_1RE0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_1RD0RD_1RF1LB_1RD0LG_1LE0RF_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2245_10 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RA_0LF1RB_1RF0RA_1LG1RE_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LA_0RF1LB_1LF0LA_1RG1LE_0LD0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E G [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_2245_11 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RA_0RF0LE_0RC1LF_0LG1RD_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LA_0LF0RE_0LC1RF_0RG1LD_1RE1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [1] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2245_12 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RC_1LF1RB_1LD0RG_1RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LC_1RF1LB_1RD0LG_1LC0RF_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2245_13 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RC_1LF1RB_1LD0RG_1RE0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LC_1RF1LB_1RD0LG_1LE0RF_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2245_14 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1RB_0RE1RA_1LF1RE_0LG0RB_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_1LD1LB_0LE1LA_1RF1LE_0RG0LB_0RG1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat E G [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2245_15 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1RB_1LC1RA_1LF1RE_0LG0RB_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_1LD1LB_1RC1LA_1RF1LE_0RG0LB_0RG1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat E G [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2245_19 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1RG_1LE0LG_0LF0LE_0RB1RD_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_0LD1LG_1RE0RG_0RF0RE_0LB1LD_1LA1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2245_24 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RC_0LE0LE_1RB0LF_0RG0LE_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LC_0RE0RE_1LB0RF_0LG0RE_1LA0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
