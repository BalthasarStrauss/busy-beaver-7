(* BEC7_1766.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1766) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1766_00 : ~halts (TM_from_str "1RB1LD_1RC---_0LD1LE_0LA1LC_1RF0LE_0RF0RG_1RC0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1766_01 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RG_---1LC_1LB1LF_1LB0RG_0RF1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E G F [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1766_02 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RC_---0LE_1LB1RF_1LG0LB_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1766_03 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RC_---1LE_0RB1LF_1LG0LB_1RC1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1766_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1RB_1LA0LE_1LF0LF_0RA1LG_1LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1766_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LE_0LA1LE_0LG1RF_1RB1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=11 *)
Lemma bec7_1766_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_1RG1RF_0LC---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_1LG1LF_0RC---_1LA0RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B D D [0] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1766_07 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1LG0LA_1RC1RF_1LD1LD_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1766_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RG_1LA0LE_0RF1LF_0LD---_1LD0RB") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1766_09 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1RB_1LF0LE_1LA0LD_0LG1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD1LB_1RF0RE_1RA0RD_0RG1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=001 *)
Lemma bec7_1766_10 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1RF_0LG0LE_1LA0LE_1RB0RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD1LF_0RG0RE_1RA0RE_1LB0LD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1766_11 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1RB0LF_1LD1LE_1RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1766_12 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_1LF0LE_0RA0LB_1LG---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1766_13 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_---0LE_1RA0LB_1LG0LB_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_1766_14 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_0RB0LE_1LF1RD_1RC---_1LB0LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_1766_15 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_1LB0LE_0LF1RG_0RD---_1LB0LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1766_16 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_1RC0LE_0LF1RG_0RD---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1766_17 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_1RC0LD_0RF0LE_1RG---_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_1LC0RD_0LF0RE_1LG---_1LB1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1766_18 : ~halts (TM_from_str "1RB1LD_1RC1RF_0RD0RC_1RE0LA_1LB---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LF_0LD0LC_1LE0RA_1RB---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1766_19 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LE1LD_1LB1LB_1LA0RG_1RA0RB_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1766_20 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RC1RD_1LA1LG_0LF---_0RD1LF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=10 *)
Lemma bec7_1766_21 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RF_0LA---_1LA1LG_0RD0RC_1RC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B C [0] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1766_22 : ~halts (TM_from_str "1RB1LE_1LC0LC_1LA1LD_0LE---_1RF0LA_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1766_23 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LF1LD_1LE1LC_1LC0LG_1RA1LA_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_1766_24 : ~halts (TM_from_str "1RB1LE_1LC1RG_0RD0LC_1LB1RE_1RF0RA_1RC0RD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_0LD0RC_1RB1LE_1LF0LA_1LC0LD_---0LC")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E C (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;1] (@nil Sym) 5000%N. Qed.
