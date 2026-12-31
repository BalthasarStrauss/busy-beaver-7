(* BEC7_2213.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2213) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2213_00 : ~halts (TM_from_str "1RB1RF_0RC1RA_1LD1LF_1RE0LD_1LC1RD_0RB1RG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LA_1RD1RF_1LE0RD_1RC1LD_0LB1LG_---1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2213_01 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_1LE1LB_1RB0LE_1RG0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LA_1RE1RB_1LB0RE_1LG0LF_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2213_02 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LC_0RE1RD_1LB1RA_1LD0RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB0RC_1LD0RC_0LE1LD_1RB1LA_1RD0LG_---0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2213_03 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RD0LC_0LE0RA_1LG1LB_1RD---_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_1LD0RC_0RE0LA_1RG1RB_1LD---_1LB1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2213_04 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RD0LC_0LE0RA_1RA1LB_0LF1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_1LD0RC_0RE0LA_1LA1RB_0RF1LG_1LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2213_05 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RE0LD_1LB0LC_0LG0RA_1RE1RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_1LE0RD_1RB0RC_0RG0LA_1LE1LA_1RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2213_07 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RE0LD_1LB0LD_---0RA_0LG0RA_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LF_1LE0RD_1RB0RD_---0LA_0RG0LA_1LA1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2213_08 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LA0LD_0RE0LC_1RA0LF_0RD---_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0RA0RD_0LE0RC_1LA0RF_0LD---_0RE0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2213_09 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LA0LD_0RE0LC_1RA1LA_0RD---_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0RA0RD_0LE0RC_1LA1RA_0LD---_0RE1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2213_10 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RE0LD_1LB0LC_1RB0RA_1RE---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_1LE0RD_1RB0RC_1LB0LA_1LE---_0RC0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2213_12 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD1LC_0LG1LB_1RA0LD_1LE0RF_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2213_13 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LD0LC_1RE1LC_1LA1RD_1RG0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1RD0RC_1LE1RC_1RA1LD_1LG0LF_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2213_14 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LE1RD_0RB1RD_1RD0LE_1LD0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1RE1LD_0LB1LD_1LD0RE_1RD0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2213_15 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LG0LD_1LE0LC_1LF1LD_0RB0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1RG0RD_1RE0RC_1RF1RD_0LB0LA_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2213_17 : ~halts (TM_from_str "1RB1RF_1RC0LB_0RD1RA_1LE1RC_1LB0RE_1RC0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RB_0LD1LA_1RE1LC_1RB0LE_1LC0LG_1LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C B [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2213_18 : ~halts (TM_from_str "1RB1RF_1RC0RC_1LD1LA_0LE0LD_1RE0RB_1RB0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LC_1RD1RA_0RE0RD_1LE0LB_1LB0LG_0RF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2213_22 : ~halts (TM_from_str "1RB1RF_1RC1LD_1RD0RA_1LB1RE_1RB0LB_1RC0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RD_1LD0LA_1RB1LE_1LB0RB_1LC0LG_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2213_23 : ~halts (TM_from_str "1RB1RF_1RC1RD_0LC0LD_1LF1RE_1LC1RD_1RA0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LD_0RC0RD_1RF1LE_1RC1LD_1LA0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat E C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1100 *)
Lemma bec7_2213_24 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD0LC_1RB1LC_1LA1RG_1RA0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LE_1RD0RC_1LB1RC_1RA1LG_1LA0LF_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] 15000%N. Qed.
