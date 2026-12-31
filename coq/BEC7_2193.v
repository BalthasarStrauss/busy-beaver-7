(* BEC7_2193.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2193) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=010 *)
Lemma bec7_2193_00 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RC0LD_1LE0LF_1RA0RG_1LD0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1LC0RD_1RE0RF_1LA0LG_1RD0LB_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat A F [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2193_01 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD1LB_1RA0RE_1RG1RA_0LE0LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD1RB_1LA0LE_1LG1LA_0RE0RC_---1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2193_02 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD1LB_1RA0RE_1RG1RA_1RB0LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD1RB_1LA0LE_1LG1LA_1LB0RC_---1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=100 *)
Lemma bec7_2193_03 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LE1LD_1LB1RG_1RF0RG_1LA---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_0RE1RD_1RB1LG_1LF0LG_1RA---_1LA0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [1] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2193_04 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LG1RD_1LF0LE_0RB1LD_1LA---_1RB0LA") c0.
Proof. solve_becpos7_vm 5000%N 2%nat A G [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2193_05 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1LE0RE_0RF1RA_---1RA_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1RE0LE_0LF1LA_---1LA_0RE0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2193_06 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1LE1RF_1RF1RA_---1LA_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1RE1LF_1LF1LA_---1RA_0RE0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2193_07 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RD1LB_1RE0RA_1LC0RF_0LC1RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1LD1RB_1LE0LA_1RC0LF_0RC1LE_---0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat E B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2193_08 : ~halts (TM_from_str "1RB0RE_1RC---_0RD0RG_0LE0RE_0LF1RB_0LA1LF_1LC0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2193_10 : ~halts (TM_from_str "1RB0RE_1RC0RC_0LD0RB_1RB1LE_1LG1LF_0LA1RD_0LC---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2193_12 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LD1LC_1RE0RB_1RA---_1RG0RF_0LB0RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=01 *)
Lemma bec7_2193_14 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LA0LD_1LC0RB_0LA1RF_1RG1LD_1RD---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C F [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2193_15 : ~halts (TM_from_str "1RB0RF_0LC0RF_0LD1LC_1RE0LG_1RA---_0LE0RF_1LF0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2193_16 : ~halts (TM_from_str "1RB0RF_0LC0RF_1RE1LD_1LC0LG_---1RA_1RB0RB_0LD1RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2193_19 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RA0LD_0LE1LD_1RC0LG_0RA1LF_---0RA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2193_20 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RE1LD_1LC0RG_---0RA_1LC1RG_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LG_1LE1RD_1RC0LG_---0LA_1RC1LG_1LF0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat F D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=1101 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2193_22 : ~halts (TM_from_str "1RB0RF_0LC1RD_1LA1LC_1RE0RD_0LF0RA_---0LG_1LA1RA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2193_23 : ~halts (TM_from_str "1RB0RF_0LC1RD_1LG0LD_1LE0RD_1LA0RG_1LE0LC_---1LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2193_24 : ~halts (TM_from_str "1RB0RF_0LC1RE_---1LD_1LA0LG_0RE0RF_1RB1RC_1LD0LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D E [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.
