(* BEC7_1505.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1505) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1505_00 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LD0LC_1RE1LA_---0RA_1RB0RG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LF_1RD0RC_1LE1RA_---0LA_1LB0LG_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1505_01 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA0RE_0LF1LC_0RC0RD_0LG---_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1505_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1LE_0LF1RC_1RB1LE_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=11 *)
Lemma bec7_1505_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RC_0LD1LE_1RF0LD_0RG0RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LC_0RD1RE_1LF0RD_0LG0LF_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D E [0;1] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1505_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_1RG1RF_0LC---_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_1LG1LF_0RC---_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1505_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD1RB_1LA1RE_0LG0LF_1LA1LE_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1505_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD1RE_1LA0LA_1RC1LF_0LG0LE_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1505_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LA1RF_0LG1LG_1RB0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1505_08 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RF0LE_1LF0LG_1LA1LB_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1505_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_1LF1LG_0RA1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1505_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RG0LE_1LA0LF_---1LE_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1505_11 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_0LE1LD_1LF0LB_1LB---_1LB1RE") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_1505_12 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_1LB0LE_0LF1RD_0RD---_1LB0LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1505_13 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_1RC0LD_0RG1RF_1RB0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_1LC0RD_0LG1LF_1LB0RB_0LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1505_14 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_1RC0LD_1RG1RF_1RB1RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_1LC0RD_1LG1LF_1LB1LC_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1505_15 : ~halts (TM_from_str "1RB1LE_0LC0RG_1RD0LB_1LE---_1LA0LF_0LD0LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1505_16 : ~halts (TM_from_str "1RB1LE_0LC1LD_1LG0LD_0LE---_1RF0LA_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1505_17 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_0LF0RA_1LC0LG_---0LD") c0.
Proof. solve_bec7_vm 1000%N 4%nat C D B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1505_18 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RE_0RE1RD_1LF1RG_1LA0LA_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LE_0LE1LD_1RF1LG_1RA0RA_1RF0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1505_19 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD0LE_1LE0RG_1LA0LF_1LC1LD_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1505_20 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RC_1LA1LF_1RD0LE_1LC1RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1LC_1RA1RF_1LD0RE_1RC1LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1505_21 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LD1LC_1RA1LA_1RC0LF_1LG0LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1505_22 : ~halts (TM_from_str "1RB1LE_1LC0RB_0RF0LD_0LE1LG_1LA0RC_---1RA_0LD1LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1505_23 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LD0LC_1RA0RB_0RG1RF_0LD1RE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RD0RC_1LA0LB_0LG1LF_0RD1LE_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1505_24 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LA1LD_1LF1LD_0LG---_0LE1RG") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
