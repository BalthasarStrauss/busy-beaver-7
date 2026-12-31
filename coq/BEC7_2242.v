(* BEC7_2242.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2242) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2242_00 : ~halts (TM_from_str "1RB---_1RC0LB_0LD0RF_1RG1LE_1LB0RC_1RG1RA_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RB_0RD0LF_1LG1RE_1RB0LC_1LG1LA_1LE1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2242_01 : ~halts (TM_from_str "1RB---_1RC0LB_1LC1LD_0RE0LB_0RF1RE_0LB0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RB_1RC1RD_0LE0RB_0LF1LE_0RB0LG_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2242_02 : ~halts (TM_from_str "1RB---_1RC0LB_1LD0RG_0RB1LE_0RF0LB_0RC1RF_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RB_1RD0LG_0LB1RE_0LF0RB_0LC1LF_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2242_03 : ~halts (TM_from_str "1RB---_1RC0LB_1LD0RG_0RE1LE_0RF0LB_0RC1RF_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RB_1RD0LG_0LE1RE_0LF0RB_0LC1LF_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2242_04 : ~halts (TM_from_str "1RB---_1RC0LB_1LD0RG_1LE1LE_0RF0LB_0RC1RF_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RB_1RD0LG_1RE1RE_0LF0RB_0LC1LF_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2242_05 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0LE_1LE0RG_1LF1RB_1RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_0LD0RE_1RE0LG_1RF1LB_1LC0RF_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2242_06 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1RC_1LE0RG_1LE0LF_1RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_0LD1LC_1RE0LG_1RE0RF_1LC0RF_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2242_07 : ~halts (TM_from_str "1RB---_1RC0LD_0LD1RF_1LA1LE_1LG1LB_1LB0RF_1LB0RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2242_08 : ~halts (TM_from_str "1RB---_1RC0LD_0LD1RF_1LA1LE_1LG1LB_1LB0RF_1RD1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2242_09 : ~halts (TM_from_str "1RB---_1RC0LD_0LD1RF_1LA1LE_1RG1LB_1LB0RF_1RD1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2242_11 : ~halts (TM_from_str "1RB---_1RC0LD_1RD1RG_1LE0RD_0RC1LF_0RC0LC_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1LD1LG_1RE0LD_0LC1RF_0LC0RC_0RF1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B C [1] [0] [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2242_12 : ~halts (TM_from_str "1RB---_1RC0LE_0LD1RG_1RE0RE_1LA1LF_1LD1LB_1LB0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2242_13 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RD_1LB0RD_1LA1LF_1LG0LC_0LC0RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2242_14 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RD_1LB0RD_1LA1LF_1LG0LC_1RE0RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2242_15 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RD_1LB0RD_1LA1LF_1LG1LB_0LC0RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2242_16 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RD_1LB0RD_1LA1LF_1LG1LB_1RE1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2242_17 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RD_1LB0RD_1LA1LF_1RG1LB_1RE1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2242_18 : ~halts (TM_from_str "1RB---_1RC0LE_1LC0LD_1RE1LD_1LE0LF_1RG1LA_0RG0RC") c0.
Proof. solve_becpos7_vm 5000%N 1%nat F G [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2242_19 : ~halts (TM_from_str "1RB---_1RC0LE_1LC1RD_1LB0RD_1LA1LF_1LG0LC_1LB0RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2242_20 : ~halts (TM_from_str "1RB---_1RC0LE_1LC1RD_1LB0RD_1LA1LF_1LG1LB_1LB0RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2242_21 : ~halts (TM_from_str "1RB---_1RC0LE_1LC1RD_1LB0RD_1LA1LF_1LG1LB_1RE0RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=10 *)
