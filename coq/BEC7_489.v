(* BEC7_489.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 489) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_489_00 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF1LD_0LE---_1RA1LE_1LG1RB_1LF0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_489_01 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LD1RB_0LF0LE_1RD---_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_489_02 : ~halts (TM_from_str "1RB0RA_1LC0RC_0LD1LC_1LE0LF_1RA1LD_0RB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_489_03 : ~halts (TM_from_str "1RB0RA_1LC1LG_1LE0LD_1LB0LB_1LF---_1RA1LF_1RC1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_489_04 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD1LB_1RB1LE_1LF0LE_1LD1LG_---1LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat F A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_489_05 : ~halts (TM_from_str "1RB0RA_1LC1RB_---1LD_0LE0LG_1LF0LA_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_489_06 : ~halts (TM_from_str "1RB0RA_1LC1RC_1RD0LB_0LA1RE_0RF---_1LG0LF_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_489_07 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD1LB_1LE0LD_1LF0LD_1RG1LE_---0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_489_08 : ~halts (TM_from_str "1RB0RA_1RC1LG_1RD1RA_0LE0RD_0LF0RE_1LB1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_489_09 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0RE1LC_1RG1RF_1RD0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0LE1RC_1LG1LF_1LD0LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_489_10 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD1RC_1LA0LD_0RF1LE_---1RG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD1LC_1RA0RD_0LF1RE_---1LG_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_489_11 : ~halts (TM_from_str "1RB0RC_1LA0RE_0RD1RC_1LE1RB_1LF1RG_1RC0LF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LE_0LD1LC_1RE1LB_1RF1LG_1LC0RF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_489_12 : ~halts (TM_from_str "1RB0RC_1LC0LE_0RE0LD_1LC0LC_1LG1RF_1RA0RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_0LE0RD_1RC0RC_1RG1LF_1LA0LB_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_489_13 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RE0LD_0LC---_1LB1RE_1RG0RF_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LF_0LE0RD_0RC---_1RB1LE_1LG0LF_0LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_489_14 : ~halts (TM_from_str "1RB0RC_1LC1LF_0RA1RD_1RA0LE_1LD1LE_1LG1RG_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E C A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_489_15 : ~halts (TM_from_str "1RB0RC_1LC1RB_0LD0LC_0RE0LB_1RF0RG_0RA1LE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LB_0RD0RC_0LE0RB_1LF0LG_0LA1RE_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=1 *)
Lemma bec7_489_16 : ~halts (TM_from_str "1RB0RC_1LC1RB_1LD0LC_0RE0LG_1LA1RF_0RD1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LB_1RD0RC_0LE0RG_1RA1LF_0LD1LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=001 *)
Lemma bec7_489_17 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_1LG0LE_0RC1LF_1LE1LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RB1LA_1RG0RE_0LC1RF_1RE1RD_1RE---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A E (@nil Sym) (@nil Sym) [0;1;1] [0;0;1] [1;1;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_489_18 : ~halts (TM_from_str "1RB0RC_1RC0RE_0LD0RA_0LF1LE_---1LC_1LG0RB_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A C [0;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_489_19 : ~halts (TM_from_str "1RB0RC_1RC1LF_0LD0RA_0LF1LE_---1LC_1LB1RG_0LA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_489_20 : ~halts (TM_from_str "1RB0RC_1RC1LF_1LD0RA_0RD0LE_0LF1LC_1LB0RG_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_489_21 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LD---_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LF_1RD---_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=01 d1=01 *)
Lemma bec7_489_22 : ~halts (TM_from_str "1RB0RD_1LC0LC_1RA0LB_1RE1RF_1RC1LF_---0RG_0LB0RD") c0.
Proof. solve_bec7_vm 1000%N 4%nat B D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_489_23 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD0RA_1RE0LD_0RB1RE_---1RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RD0LA_1LE0RD_0LB1LE_---1LG_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_489_24 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LA0RD_0RA0RE_0LC---_1LB0LG_0LF1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat F D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.
