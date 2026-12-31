(* BEC7_2178.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2178) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2178_00 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1LE_1LA0RD_1LF1LG_1LC---_1LC1LB") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C D [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2178_01 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LD0RB_0LE0RG_1LF---_1LA1LF_0RD0RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=1100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2178_03 : ~halts (TM_from_str "1RB0LC_0LB0RC_1LD0RC_0LE1LD_1RA1LF_---1LG_1LD0LA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2178_04 : ~halts (TM_from_str "1RB0LC_0RC0LE_0LD0RC_0RE1LF_1RC1LG_1LA---_1LE0RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2178_05 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD1RF_1LD0LE_1RB0LE_0RG1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RF_1RD1LF_1RD0RE_1LB0RE_0LG1LA_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2178_08 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD1RF_1LD0LE_1RB0LE_0RG1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD1LF_1RD0RE_1LB0RE_0LG1LA_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2178_09 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LC_0RE1RD_1LB1RF_1RG1LG_0RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RC_0LE1LD_1RB1LF_1LG1RG_0LD1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2178_10 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LC_0RE1RF_1LB1RF_1RG1RD_0RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RC_0LE1LF_1RB1LF_1LG1LD_0LD1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2178_11 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LC_0RE1RG_1LB1RF_1LF1RD_0RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RC_0LE1LG_1RB1LF_1RF1LD_0LD1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2178_13 : ~halts (TM_from_str "1RB0LC_1LA0RF_0RD0LA_1RE0RB_0LF1RC_0LD1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0LD0RA_1LE0LB_0RF1LC_0RD1LG_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2178_14 : ~halts (TM_from_str "1RB0LC_1LA0RF_0RD0LA_1RE0RG_0LF1RC_0LD1RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0LD0RA_1LE0LG_0RF1LC_0RD1LA_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2178_15 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0LE_1LE---_0RF0LG_0RC1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0RE_1RE---_0LF0RG_0LC1LF_0RB0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2178_16 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0RC_1LE---_0RF0LG_0RC1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0LC_1RE---_0LF0RG_0LC1LF_0RB0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2178_17 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD0LA_1RE0RA_1RB1RF_0RD---_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0LD0RA_1LE0LA_1LB1LF_0LD---_0RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2178_18 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD0LA_1RE1RB_1RF1RC_0LD0RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0LD0RA_1LE1LB_1LF1LC_0RD0LF_1RE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2178_19 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RD0LA_1RE0RF_0LF1RC_---1RA_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LG_0LD0RA_1LE0LF_0RF1LC_---1LA_1LB1RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2178_20 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RD0LA_1RE0RF_1RB1RC_---1RE_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LG_0LD0RA_1LE0LF_1LB1LC_---1LE_0RF1RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2178_24 : ~halts (TM_from_str "1RB0LC_1LC0RB_0RF0LD_1LE1LG_1LA1RB_1LE1RA_1LB---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
