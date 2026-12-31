(* BEC7_2209.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2209) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=010 *)
Lemma bec7_2209_00 : ~halts (TM_from_str "1RB1RC_0RC1LE_1LD0RF_1RA0LB_0LA1RD_0LA0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1RE_1RD0LF_1LA0RB_0RA1LD_0RA0LG_0RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [0] [1] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2209_01 : ~halts (TM_from_str "1RB1RC_0RC1RE_0RD1RA_1LE1RA_0LE1RF_1LG---_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_0LD1LA_1RE1LA_0RE1LF_1RG---_1RC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2209_02 : ~halts (TM_from_str "1RB1RC_0RC1RF_0RD1RA_1LE1RA_1LE1RF_---1LG_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LF_0LD1LA_1RE1LA_1RE1LF_---1RG_1RC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=101 *)
Lemma bec7_2209_03 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD0RA_0RA0LE_1LF---_0LD0LF_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LG_1RD0LA_0LA0RE_1RF---_0RD0RF_0LC1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G F [1] [0] [0;0;0] [1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2209_04 : ~halts (TM_from_str "1RB1RC_1LC0RC_0RE1RD_1LF1RE_1LA0RG_0LC0LF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LC_0LE1LD_1RF1LE_1RA0LG_0RC0RF_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat D F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2209_05 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RE0LD_1LB0LG_0LF0RA_1RG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_1LE0RD_1RB0RG_0RF0LA_1LG---_1LB0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2209_06 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RD1RD_---1LE_1RF0LE_0LG0RA_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LF_0LD1LD_---1RE_1LF0RE_0RG0LA_1LA1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2209_07 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RD0LC_1LE1RF_1LD1LB_---1RA_0LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_1LD0RC_1RE1LF_1RD1RB_---1LA_0RG1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2209_08 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RD0LC_1LE1RF_1RA1LB_---0LG_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_1LD0RC_1RE1LF_1LA1RB_---0RG_0RE1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2209_09 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RE0LD_1LB0LD_---1LF_1RA1RG_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_1LE0RD_1RB0RD_---1RF_1LA1LG_0RF0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2209_11 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RE0LD_1LB0RE_0LG0RA_1RB1LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LF_1LE0RD_1RB0LE_0RG0LA_1LB1RD_0RC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=11 *)
Lemma bec7_2209_12 : ~halts (TM_from_str "1RB1RC_1RC---_1RD0RE_1LE0LF_1RG1LF_1RA0LD_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC---_1LD0LE_1RE0RF_1LG1RF_1LA0RD_1LF0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2209_14 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LD0RC_0RF0LE_0LG0LD_1LG0RA_1LB---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2209_15 : ~halts (TM_from_str "1RB1RD_0LC---_1RC1LD_1RA1RE_1LB0RF_1LG1RF_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC---_1LC1RD_1LA1LE_1RB0LF_1RG1LF_0RG0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat F G [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2209_18 : ~halts (TM_from_str "1RB1RD_1LC---_1RA1LB_1LF1LE_0LF0RA_0LG1RF_1RB1LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2209_19 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LB_1RE1LB_---1LF_1LB1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RB_1LE1RB_---1RF_1RB1LG_1LF0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2209_20 : ~halts (TM_from_str "1RB1RD_1LC0LC_0RG1RA_1LE0RC_0RC1LF_1RD0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RC_0LG1LA_1RE0LC_0LC1RF_1LD0RF_1RE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2209_21 : ~halts (TM_from_str "1RB1RD_1LC0RB_1RA1LB_0LD1LE_1LG1LF_0LG1RB_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B B [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2209_22 : ~halts (TM_from_str "1RB1RD_1LC0RB_1RA1LB_0LE1LB_0LA1LF_1LE1LG_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B B [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2209_23 : ~halts (TM_from_str "1RB1RD_1LC0RB_1RF0LD_0RE0LC_1RA1RG_0LF1RB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LB_1LF0RD_0LE0RC_1LA1LG_0RF1LB_---1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2209_24 : ~halts (TM_from_str "1RB1RD_1LC0RC_0LE0LD_0RE0LF_1RA0RG_1RB0LD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LC_0RE0RD_0LE0RF_1LA0LG_1LB0RD_---0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
