(* BEC7_2173.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2173) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2173_00 : ~halts (TM_from_str "1RB---_1RC0RD_0RD0LE_1LE0RG_1LF1RB_1RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0LD0RE_1RE0LG_1RF1LB_1LC0RF_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2173_01 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RD_1RF0LE_0RD1LC_1RB0RG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RD1LD_1LF0RE_0LD1RC_1LB0LG_0LA0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2173_02 : ~halts (TM_from_str "1RB---_1RC0RD_1RD1RC_1LE0RG_1RG1LF_0LD0LB_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1LD1LC_1RE0LG_1LG1RF_0RD0RB_1LA0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2173_03 : ~halts (TM_from_str "1RB---_1RC0RE_0RD0LG_1LE0RC_1LF0RG_1RC0LF_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0LD0RG_1RE0LC_1RF0LG_1LC0RF_1LA1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2173_05 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RF_1LE0LD_1RE0RB_0LA0RG_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RC_1RD0LF_1RE0RD_1LE0LB_0RA0LG_0RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2173_06 : ~halts (TM_from_str "1RB---_1RC1LD_0LD0LF_1LF1RE_1RD0RG_0RG0LC_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_0RD0RF_1RF1LE_1LD0LG_0LG0RC_0LA1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2173_09 : ~halts (TM_from_str "1RB---_1RC1LE_1RD0RF_1LE0LB_1LB0LF_0LA1LG_0RC0LB") c0.
Proof. solve_becpos7_vm 5000%N 2%nat B F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2173_10 : ~halts (TM_from_str "1RB---_1RC1LF_0LD1RE_1LB0RE_1LC0RE_1LA0LG_1RC0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D E [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1000 *)
Lemma bec7_2173_11 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0RF_1LE1RA_1LF0LE_1RC0LB_0RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_1LD0LF_1RE1LA_1RF0RE_1LC0RB_0LE0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat D E [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2173_13 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_1RG0LE_1LC0LF_0RE0LE_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RD0LG_1LG0RE_1RC0RF_0LE0RE_0RA0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2173_14 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RB_1RC1LE_1LD0LF_1LA0LE_1RC1LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E G [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2173_15 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RB_1RF1LE_1LF0LE_0LA1LD_1RC1LC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E G [1] [1] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2173_18 : ~halts (TM_from_str "1RB0LA_0LC0LF_0RD1RC_1LE1RF_1LA0RA_---1RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RF_0LD1LC_1RE1LF_1RA0LA_---1LG_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2173_19 : ~halts (TM_from_str "1RB0LA_0LC0RC_0LF1RD_1RE---_0RB0RE_1RG1LF_1RE1LA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=1010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2173_21 : ~halts (TM_from_str "1RB0LA_0LC1RB_1LE1RD_0RC1RF_1LA0RG_1RB0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_1RE1LD_0LC1LF_1RA0LG_1LB0LE_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2173_22 : ~halts (TM_from_str "1RB0LA_0LC1RB_1LE1RD_0RC1RF_1LA1RD_1RG0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_1RE1LD_0LC1LF_1RA1LD_1LG0LF_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2173_24 : ~halts (TM_from_str "1RB0LA_0LC1RD_0RG1LD_0LE0RG_1LF---_1LA1LF_1LC0RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
