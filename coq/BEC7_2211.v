(* BEC7_2211.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2211) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2211_04 : ~halts (TM_from_str "1RB1RE_0RC1RC_0LD0RF_1LA1LD_1LF0LE_1LG0RF_1RB---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=1100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2211_07 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD0RC_1LA0LD_---0RF_0LA1LC_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD0LC_1RA0RD_---0LF_0RA1RC_1RF1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B D [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2211_09 : ~halts (TM_from_str "1RB1RE_1LC---_0LG1RD_0RF0RE_0RF0LA_1LB1RA_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_0RG1LD_0LF0LE_0LF0RA_1RB1LA_1RD0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E G [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2211_10 : ~halts (TM_from_str "1RB1RE_1LC---_0RE0RD_0LF1RC_1LF0LD_1RA1LG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_0LE0LD_0RF1LC_1RF0RD_1LA1RG_0RA0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat E G [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2211_11 : ~halts (TM_from_str "1RB1RE_1LC---_1LG1LD_1RA0LF_1LD0RE_0LB1LC_1LD0RF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2211_12 : ~halts (TM_from_str "1RB1RE_1LC0LE_1LE1RD_1RA1RC_0RF0LB_0RG0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RE_1RE1LD_1LA1LC_0LF0RB_0LG0RG_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C B [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2211_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LF1LD_1RB0LD_1RF1RF_1RA1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_0RF1RD_1LB0RD_1LF1LF_1LA1LG_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A D [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2211_14 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RD1LB_0LE0RD_0RF1LF_0LG0LC_1RA---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2211_15 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LE0LD_1LB0LD_1RF---_0LG0RA_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_0RE0RD_1RB0RD_1LF---_0RG0LA_1LA0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2211_16 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RD0LC_0LE1LE_1RF---_0LG0RA_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_0LD0RC_0RE1RE_1LF---_0RG0LA_1LA1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2211_17 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LE0LD_1LB0LC_1RA0LF_1LG0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1RE0RD_1RB0RC_1LA0RF_1RG0LA_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2211_18 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_1LB1RF_1RG1LF_0LC0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1LA0RD_1RB1LF_1LG1RF_0RC0LA_---1RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2211_22 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0RF_1LE1RD_1LF0RA_0LA0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LG_1LD0LF_1RE1LD_1RF0LA_0RA0RF_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat C F [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
