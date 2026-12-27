(* BEC7_2124.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2124) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2124_00 : ~halts (TM_from_str "1RB1LC_1RC1LB_1RD0RC_0LD1LE_0LF0LA_1RB0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_2124_01 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA0LD_1LE0RF_1LC1LG_1RD0RF_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2124_02 : ~halts (TM_from_str "1RB1LD_0LC1RE_0RF1RD_1LA0RC_0LE1RB_0RG---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LE_0LF1LD_1RA0LC_0RE1LB_0LG---_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_2124_03 : ~halts (TM_from_str "1RB1LD_0RC1RG_0LD---_1LE0LD_1LA1LF_1LC0RA_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat E G B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2124_04 : ~halts (TM_from_str "1RB1LD_1LC0LG_1RA1LB_1RE0LD_0RE0RF_0LA0RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2124_05 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_1LC0RA_1LB1LE_0RG1RB_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2124_06 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA1LE_---1LC_1LB1RF_0LC0RG_0RF1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2124_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0RA_1RF0LG_0LG1LB_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2124_08 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LF0LE_1RD0LF_---1LG_1RB0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2124_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_---1LE_0RA1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2124_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RC0LE_1LF0LG_1RB1LC_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_2124_11 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_---0LF_0LG0LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2124_12 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LD1LC_1RA1LE_1RA1LF_1RC0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2124_13 : ~halts (TM_from_str "1RB1LE_1RC---_0LD0LC_0RG1RE_1RF1LA_1LD0RF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_0RD0RC_0LG1LE_1LF1RA_1RD0LF_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_2124_14 : ~halts (TM_from_str "1RB1LE_1RC0RD_0RD0LA_1LB0RC_0LB1LF_0LB0LG_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2124_15 : ~halts (TM_from_str "1RB1LE_1RC0RD_1RD1RF_0LA0RB_1LA0LF_0RG0LC_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2124_16 : ~halts (TM_from_str "1RB1LE_1RC1LB_0RD0RC_0LE0RG_0LA0LF_1LA0LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2124_17 : ~halts (TM_from_str "1RB1LF_0LC1RD_0RD1LA_1RE1LD_0LC0RE_1RD0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2124_18 : ~halts (TM_from_str "1RB1LF_1LC0RF_0LC0LD_1RE1RB_1RD---_0RB1RG_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LF_0RC0RD_1LE1LB_1LD---_0LB1LG_0LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2124_19 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD0LC_0RD0RE_1LA1RE_1LG0LB_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2124_20 : ~halts (TM_from_str "1RB1LF_1LC1RD_---1LD_0RE0RD_1RF0RB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_---1RD_0LE0LD_1LF0LB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2124_21 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD1LC_1LE0RD_0LB0LA_1RD0LF_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2124_22 : ~halts (TM_from_str "1RB1LG_0LC---_1LD0RC_0LE1LD_1RF1LA_1RC0LC_0RG0LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2124_23 : ~halts (TM_from_str "1RB1LG_0LC0LE_1LD1RC_0LG1RE_1RF1LE_0RB0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2124_24 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RC_1LE0LF_1LF0LE_0LA1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
