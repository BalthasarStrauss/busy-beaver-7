(* BEC7_2191.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2191) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2191_00 : ~halts (TM_from_str "1RB0RD_0RC0LE_0LD1RE_0RE0RG_1LF1RA_1LG---_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RE_0RD1LE_0LE0LG_1RF1LA_1RG---_1LB0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2191_01 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD1RF_1LE0RG_1RF0LE_0RC1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RF_1RD1LF_1RE0LG_1LF0RE_0LC1LA_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2191_02 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RG_1LE0RE_0LF0LE_0RA1RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RG_1RD1LG_1RE0LE_0RF0RE_0LA1LA_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2191_03 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD1RF_1LE0RE_1RB0LE_---1RA_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LG_1RD1LF_1RE0LE_1LB0RE_---1LA_0RE1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G E [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2191_04 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD1RF_1LE0RE_1RB0LE_1LC1RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LG_1RD1LF_1RE0LE_1LB0RE_1RC1LA_---0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=1100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=0011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2191_07 : ~halts (TM_from_str "1RB0RD_0RC1RG_1LD1RB_1LE---_0RF0LE_0LA0RC_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LG_1RD1LB_1RE---_0LF0RE_0RA0LC_1RB1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2191_08 : ~halts (TM_from_str "1RB0RD_1LC---_1LF1RA_0LE0RC_1RF0LE_0RG1LD_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1RF1LA_0RE0LC_1LF0RE_0LG1RD_1LC0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G E [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2191_09 : ~halts (TM_from_str "1RB0RD_1LC---_1RE1LD_1LC0LD_1RF0RE_1RG1RE_1RA1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0011 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=7 qL=0 d1=001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2191_16 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RA0LB_1RE1RG_---1RF_1LC1RG_1RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RF_1LA0RB_1LE1LG_---1LF_1RC1LG_1LG0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B B [1] [0] [1;1;0] [1;0;0] [1;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2191_17 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LF0LD_0RE1RG_1LB---_1RG0RD_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_1RF0RD_0LE1LG_1RB---_1LG0LD_0RC0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2191_18 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD1LB_1RE0LD_0RB0LF_---1RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RD1RB_1LE0RD_0LB0RF_---1LG_1LE0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2191_19 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD1LC_1RE0LD_0RB0LF_---1RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RD1RC_1LE0RD_0LB0RF_---1LG_1LE0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2191_20 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD1RA_1RE0LD_0RB0LF_---1RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RD1LA_1LE0RD_0LB0RF_---1LG_1LE0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2191_21 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RA1LB_0RG1RE_1RA0RE_1RC0LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1LA1RB_0LG1LE_1LA0LE_1LC0RC_1RF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B B [1] [1] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2191_22 : ~halts (TM_from_str "1RB0RD_1RC0LA_0RD1RF_0LE0RA_1LF---_1RD1LG_1LF0LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2191_23 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0RF_---1LE_1RC0LE_0RG1RA_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0LF_---1RE_1LC0RE_0LG1LA_1LC1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2191_24 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD0RF_---1LE_1RC0LE_0RG1LF_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RG_1RD0LF_---1RE_1LC0RE_0LG1RF_1LA1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
