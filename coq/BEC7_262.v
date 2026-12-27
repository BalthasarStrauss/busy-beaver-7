(* BEC7_262.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 262) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_262_00 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_0RE0LF_0LG0LA_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_262_01 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LB_1LE0RD_0LA0LF_1LG1RA_0LB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=01 *)
Lemma bec7_262_02 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RB_1LE---_0LA1LF_1LD0LF_0LE1RC") c0.
Proof. solve_bec7_vm 1000%N 0%nat E C B [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_262_03 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LD0LC_1LE0LG_1LA0LG_1RB0RB_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_262_04 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA0RD_0RE1RE_1LF0RD_0LG1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA0LD_0LE1LE_1RF0LD_0RG1RC_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_262_05 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LA0RC_0LF0LC_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_262_06 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LG_0LD1LF_---0LD_0LD0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_262_07 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD1RB_0RF0LE_0LA0LD_0RG0RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD1LB_0LF0RE_0RA0RD_0LG0LD_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_262_08 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RA1LD_0LE---_1RA1RF_1LA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_262_09 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1LG_0LE0RD_0LA1RE_1LG---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_262_10 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0LG_1RE0LB_0LF1LC_1LA1LE_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_262_11 : ~halts (TM_from_str "1RB1LF_1LB1RC_1RD1LC_1RE0RD_0LF1LG_0LA1LE_---1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_262_12 : ~halts (TM_from_str "1RB1LF_1LC---_1RD1LC_1RE0RD_0LF0LG_0LA1LE_---0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_262_13 : ~halts (TM_from_str "1RB1LF_1LC---_1RD1LC_1RE0RD_0LF1LG_0LA1LE_---1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_262_14 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RF0RD_---1RE_0RB0RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0LF0LD_---1LE_0LB0LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G A [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_262_15 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LD0RD_1RA0LE_1LA1LD_---0RC_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_262_16 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD0RC_0LE1LB_0LA1LE_0LE0LF_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_262_17 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD1RB_1LE0LD_0RA1LD_1LG---_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD1LB_1RE0RD_0LA1RD_1RG---_1RA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_262_18 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0RE_1LE0RD_0LE0LA_---1LA_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD0LE_1RE0LD_0RE0RA_---1RA_0LC0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_262_19 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_1LE0LG_0LF---_0LC0LA_1LA0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_262_20 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LE_0LC0LG_1RA1LF_---0RD_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_262_21 : ~halts (TM_from_str "1RB1LG_0RC0RD_1RD---_1RE0RF_1LF1RD_1LA0LG_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LD_1LD---_1LE0LF_1RF1LD_1RA0RG_1LB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_262_22 : ~halts (TM_from_str "1RB1LG_0RC1LC_1RD1LF_0LE0RD_0LA1LA_1LC0LF_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_262_23 : ~halts (TM_from_str "1RB1LG_1LC---_0RC0RD_1RF1RE_0RD0RB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0LC0LD_1LF1LE_0LD0LB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_262_24 : ~halts (TM_from_str "1RB1LG_1LC0LG_1RE0LD_1LE0LA_0LF0RE_1RA---_1LA0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
