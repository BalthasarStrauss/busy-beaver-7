(* BEC7_402.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 402) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_402_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD1RF_1LE0LA_1LA1LF_0LG0LD_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_402_01 : ~halts (TM_from_str "1RB1LD_1RC0RD_0RD0RC_0LE0RA_1LF0LG_0LA1LF_---0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat F C D [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_402_02 : ~halts (TM_from_str "1RB1LD_1RC0RE_0RD0RG_1LA0LA_1LF0RE_0LF0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_0LD0LG_1RA0RA_1RF0LE_0RF0RA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_402_03 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LD1RB_1LA0LD_1RC1RF_0RG0RB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RD1LB_1RA0RD_1LC1LF_0LG0LB_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_402_04 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0RC_---1LE_0LF1LF_1LB0LG_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_402_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1RF0LG_1RG1LB_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_402_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LE0LE_0RF0LG_0LD1LA_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_402_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1LA0LF_---1LE_0RG1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_402_08 : ~halts (TM_from_str "1RB1LD_1RC1LE_1RD0RC_1LA1RC_1LB0LF_1LG0LE_0RB---") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_402_09 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_1RE1RD_1RF1RG_1LB0LB_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_402_10 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_1RC0LE_0LF1RG_0RB---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_402_11 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_1RC0LD_1RG1RF_1RB0LB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_1LC0RD_1LG1LF_1LB0RB_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_402_12 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LC_0LA0RD_1LF0RF_1RC0LG_1RD0LB") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_402_13 : ~halts (TM_from_str "1RB1LE_0RC0LB_1RD0RG_1RE1LG_0LF---_1LC1LA_0RC0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_402_14 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RC_0LA0LF_1LA1RG_0LE1LF_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_402_15 : ~halts (TM_from_str "1RB1LE_0RC1RB_0LC1RD_1LA---_1LA0RF_0RG1RE_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_0RC1LD_1RA---_1RA0LF_0LG1LE_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_402_16 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA0RB_1RC0LG_---1LF_1LG0LD_1LD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_402_17 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RG_1LE1RD_1LB0LE_---0LA_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1LG_1RE1LD_1RB0RE_---0RA_0LC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_402_18 : ~halts (TM_from_str "1RB1LE_1LC0RB_0RF0LD_0LE0LF_1LA0RC_0RG1RA_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_402_19 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD0RC_0LA1LD_0LA1LF_1RD0LB_1LD---") c0.
Proof. solve_bec7_vm 1000%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_402_20 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_1RB1RE_1LF0LG_1LB0LA_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_402_21 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD0RC_0LA1RA_1LF1RC_---1RB_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=111 *)
Lemma bec7_402_22 : ~halts (TM_from_str "1RB1LE_1RC1RF_0RD1RF_1LE0RG_0LB1LD_0LA0RB_---1LF") c0.
Proof. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [0;1;1] [1;1;1] [0;1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_402_23 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_0LE0LE_1LA1RE_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_402_24 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_1RC0LE_1LA1RF_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
