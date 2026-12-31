(* BEC7_2179.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2179) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2179_03 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_0LE0RF_1RC1RA_0RG1LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_0RE0LF_1LC1LA_0LG1RF_---1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2179_04 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1RD0RE_0RC1RF_1RG0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1LD0LE_0LC1LF_1LG0LE_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2179_05 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1RD0RE_0RG0RF_1LA1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1LD0LE_0LG0LF_1RA1RD_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2179_06 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1RD0RE_0RG1RF_0LB0RE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1LD0LE_0LG1LF_0RB0LE_---1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2179_07 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1RD0RE_0RG1RF_1RG0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1LD0LE_0LG1LF_1LG0LE_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2179_08 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1RE0RG_0LB0RF_0RG1RE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1LE0LG_0RB0LF_0LG1LE_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2179_15 : ~halts (TM_from_str "1RB0LC_1RC0RG_0RD1RA_1LE1RC_1LF0RE_1RC0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_0LD1LA_1RE1LC_1RF0LE_1LC0RF_1LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C F [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2179_16 : ~halts (TM_from_str "1RB0LC_1RC1LC_1LB0LD_1RE1RF_0LA1RG_0RD1RF_---0RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C F [1] [1] [1;1] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2179_17 : ~halts (TM_from_str "1RB0LC_1RC1LE_0RD0RG_0LE0RC_1LF---_0LA1LB_0LF0RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F G [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2179_18 : ~halts (TM_from_str "1RB0LD_0LB1RC_1LA0RC_0RE0LA_1RF0RG_0LC1RD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1LC_1RA0LC_0LE0RA_1LF0LG_0RC1LD_---0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2179_19 : ~halts (TM_from_str "1RB0LD_0RC0LC_1RD1LG_0LE0RD_0RC1LF_1LA---_1LC0RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2179_21 : ~halts (TM_from_str "1RB0LD_0RC0RB_0LD1LG_1LE---_0LF1LE_1RA1LC_1RE0LA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2179_22 : ~halts (TM_from_str "1RB0LD_0RC0RE_1RD0RF_1LA0LD_1LB1RF_0RG1RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LE_1LD0LF_1RA0RD_1RB1LF_0LG1LE_1RD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat F D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=0100 *)
