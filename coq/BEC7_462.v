(* BEC7_462.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 462) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_462_00 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RC_1LA0RB_1RD0LE_1RC1RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1LC_1RA0LB_1LD0RE_1LC1LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_462_01 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LD1LC_1RA1LA_1LC0LF_1LG0LF_1RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_462_02 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LF1LD_0LE1LC_1LC0LG_1RA1LA_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_462_03 : ~halts (TM_from_str "1RB1LE_1LC1LF_1RD0LB_1LA0RE_0RD1RC_1LC1LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_462_04 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RG_0LG0LE_0LF1LE_1LB---_0RC0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_462_05 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RA1LA_1RF1RF_1RC0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_462_06 : ~halts (TM_from_str "1RB1LE_1RC1LB_0RD0RC_1LE1RC_0LF---_1LA1LG_0LE0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_462_07 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA1RG_0LF0RE_1LD0LF_---0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_462_08 : ~halts (TM_from_str "1RB1LF_0LC0RE_0LF1LD_0RB1LB_1RA0RB_1LA1RG_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_462_09 : ~halts (TM_from_str "1RB1LF_0LC0RE_1RA1LD_1LB0LF_0RC0RB_1LA1RG_---0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_462_10 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LC_1RB0RE_1RB0RD_0LG0LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_462_11 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RC_1RE0LE_0LA1LE_1RG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_462_12 : ~halts (TM_from_str "1RB1LF_1LC---_0RC0RD_1LE1RD_1LA0LF_1LG1LF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_462_13 : ~halts (TM_from_str "1RB1LF_1LC---_1LA1LD_1RE0LD_0RE1RC_0LG1LC_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_462_14 : ~halts (TM_from_str "1RB1LF_1LC1LE_1RD1LC_1RE0RD_0LF0RG_0LA1RG_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_462_15 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LA0LD_0LE0RA_1RC1RB_0RB0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RA0RD_0RE0LA_1LC1LB_0LB0RG_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_462_16 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1LG_---1LE_0LF1RE_0LA1LC_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_462_17 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RG_1LE1RD_---0LF_1LA0LD_1LC1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_462_18 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RB_1LE0LF_---0LF_1LA1LG_0LD0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_462_19 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD0RB_0LE0LD_1LF1LG_1LA0LE_0LF---") c0.
Proof. solve_bec7_vm 1000%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_462_20 : ~halts (TM_from_str "1RB1LF_1RC1LA_1RD1LD_1LE0RD_0LB1LE_0RC0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_462_21 : ~halts (TM_from_str "1RB1LF_1RC1LA_1RD1LE_1LE0RD_0LB1LE_1RC0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=11 *)
Lemma bec7_462_22 : ~halts (TM_from_str "1RB1LF_1RC1LB_1RD0RC_0LE1RG_0LA1LE_0LE0LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_462_23 : ~halts (TM_from_str "1RB1LF_1RC1RB_0RD---_1LE0RG_0LE1RF_1LA0RG_0RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LB_0LD---_1RE0LG_0RE1LF_1RA0LG_0LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_462_24 : ~halts (TM_from_str "1RB1LG_0LC---_1LD0LC_0RE1RA_0RF1RD_1LC1RE_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1RD0RC_0LE1LA_0LF1LD_1RC1LE_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
