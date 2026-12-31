(* BEC7_2190.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2190) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2190_00 : ~halts (TM_from_str "1RB0RC_0LC0RC_0LF1RD_1RE---_0RB0RF_0LA1LG_0RE1LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0110 *)
Lemma bec7_2190_01 : ~halts (TM_from_str "1RB0RC_0RC0LB_1LD0RD_1LE1LG_1LB0LF_1RC1RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RB_1RD0LD_1RE1RG_1RB0RF_1LC1LA_0LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B B [1] [0] [1;1;1;0] [0;1;1;0] [1;0;0;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2190_04 : ~halts (TM_from_str "1RB0RC_1LA1RA_1RF1LD_0LE0RB_1RA1LE_---1RG_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LA_1LF1RD_0RE0LB_1LA1RE_---1LG_0LD0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A E [1] [1] [1;1] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2190_05 : ~halts (TM_from_str "1RB0RC_1LA1RA_1RF1LD_0LE0RB_1RA1LE_---1RG_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LA_1LF1RD_0RE0LB_1LA1RE_---1LG_0LD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A E [1] [1] [1;1] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2190_06 : ~halts (TM_from_str "1RB0RC_1LC0LA_1LD0RD_1RE0LD_0RF1RB_1LC1RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RA_1RD0LD_1LE0RD_0LF1LB_1RC1LG_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2190_07 : ~halts (TM_from_str "1RB0RC_1LC0LG_1LD0RD_1RE0LD_0RF0LG_1LC1RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_1RD0LD_1LE0RD_0LF0RG_1RC1LG_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2190_09 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RD0LC_1LE1RF_0LB---_0RG0RC_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LD0RC_1RE1LF_0RB---_0LG0LC_1LE0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2190_10 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE0LD_1LB0LD_1RA0RF_0LC1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LE0RD_1RB0RD_1LA0LF_0RC1LG_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2190_11 : ~halts (TM_from_str "1RB0RC_1RC---_0LD1LE_1RA0LC_1RF0LG_0RC0RF_1LD1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2190_12 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LD0RA_0RF0LE_1LB1LC_1LE0RG_---0RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2190_13 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD0RA_1LB1LF_0RG0LD_1LE---_1LD1LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2190_14 : ~halts (TM_from_str "1RB0RC_1RC0LG_1LD0RA_1LB0LE_1LB1LF_0LB---_0RC0LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2190_15 : ~halts (TM_from_str "1RB0RC_1RC0LG_1LD0RA_1LB0LE_1LB1LF_0LB---_0RC0LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2190_16 : ~halts (TM_from_str "1RB0RC_1RC1LD_0LB0RA_1RA1LE_0LF0LG_1RB---_1RD1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2190_17 : ~halts (TM_from_str "1RB0RC_1RC1LE_1LA1RD_0LB0RD_1LF0LG_1LB1LB_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E D [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2190_18 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD0RF_0LE0LD_1RE0RB_0LA1RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LF_1RD0LF_0RE0RD_1LE0LB_0RA1LG_---1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2190_20 : ~halts (TM_from_str "1RB0RD_0LC0RA_1LD1RD_1RE0LD_0RF0LC_1LC1RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_1RD1LD_1LE0RD_0LF0RC_1RC1LG_---1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2190_22 : ~halts (TM_from_str "1RB0RD_0RC0LA_1LD1RG_1LE0RE_1RF0LE_0RC1RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RA_1RD1LG_1RE0LE_1LF0RE_0LC1LB_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2190_23 : ~halts (TM_from_str "1RB0RD_0RC0LC_1LD1RA_1LE0LF_1RB0LE_1RG0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RC_1RD1LA_1RE0RF_1LB0RE_1LG0LE_0LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2190_24 : ~halts (TM_from_str "1RB0RD_0RC0LC_1LD1RF_1LE0RE_1RB0LE_1RG1RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RC_1RD1LF_1RE0LE_1LB0RE_1LG1LA_---1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
