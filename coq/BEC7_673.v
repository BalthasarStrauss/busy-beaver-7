(* BEC7_673.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 673) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_673_00 : ~halts (TM_from_str "1RB1LE_1RC1RD_0RD0LF_1LA0RD_1LF0RC_1LG---_0LB0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_673_01 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RA1LD_0RD0LE_1RA1RF_1LA0LG_0LF---") c0.
Proof. solve_bec7_vm 1000%N 4%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_673_02 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RE1LD_0LE0LF_0LF---_1RG0LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_673_03 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_0LE0LF_1RA---_1LG0LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_673_04 : ~halts (TM_from_str "1RB1LF_0LC1LA_0LB1RD_0RE0RG_1RC0RD_0LA0LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E D [0;1] [1;1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_673_05 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0LE_1RE0RD_0RF0LB_1LG0RE_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1LD0RE_1LE0LD_0LF0RB_1RG0LE_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E G A [1] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=01 *)
Lemma bec7_673_06 : ~halts (TM_from_str "1RB1LF_0RC1RA_1RD0RD_1RE0RC_1LB1RD_1LA0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LA_1LD0LD_1LE0LC_1RB1LD_1RA0RG_---0RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat D G A [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_673_07 : ~halts (TM_from_str "1RB1LF_0RC1RA_1RD0RD_1RE0RG_1LB1RD_1LA0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LA_1LD0LD_1LE0LG_1RB1LD_1RA0RF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D F F [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_673_08 : ~halts (TM_from_str "1RB1LF_1LB1RC_1RD1LC_1RE0RD_0LF1LG_0LA1LE_---1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_673_09 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD0LC_0RD0RE_1LA1RE_---0LG_0LA0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_673_10 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RG_1LE1LD_1RA---_1LA0LA_1RC1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_673_11 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RG_1LE1RD_---0LF_1LA0LD_1RC0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_673_12 : ~halts (TM_from_str "1RB1LF_1RC0RC_0LD0RB_1RE1LC_1LF1LG_1LA0LE_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=01 *)
Lemma bec7_673_13 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD0RB_0LD1LE_1LE0LA_1LA0LG_0RB---") c0.
Proof. solve_bec7_vm 1000%N 0%nat F C B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_673_14 : ~halts (TM_from_str "1RB1LF_1RC0RF_1LD0RE_1RE0LD_0LA0LG_1RB1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LF_1RD0LE_1LE0RD_0RA0RG_1LB1RE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_673_15 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD1LC_0LB0RD_1RC0LF_1LG0LA_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_673_16 : ~halts (TM_from_str "1RB1LF_1RC1LG_0LD0RC_0LA0RE_1RD0LA_1LG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_673_17 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD1RE_1LB1RD_1LA---_0LF0LB_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_0LD1LE_1RB1LD_1RA---_0RF0RB_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_673_18 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RD1LC_0LE1LD_1RA0LF_---1LG_1LA1RE") c0.
Proof. solve_bec7_vm 1000%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_673_19 : ~halts (TM_from_str "1RB1LG_0LC0RB_1LF1RD_1LE---_1RB1LE_0RG0LG_0LA0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_673_20 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RE1LD_0RB0LF_1RB---_1LE1RG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_673_21 : ~halts (TM_from_str "1RB1LG_0RC---_0LD1LC_1RE1LA_1RF0LF_1LC0RF_1RC0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_673_22 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0LE_1LC1RE_1LF---_0RF1RA_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_673_23 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0LF_1RC1LE_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_673_24 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RB_1RE0LB_0LF1LC_1LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.
