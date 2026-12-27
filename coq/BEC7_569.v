(* BEC7_569.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 569) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_569_00 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1RB_1LB0LE_1LA0LD_1RC0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD1LB_1RB0RE_1RA0RD_1LC0LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_569_01 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LF0LG_1LA0RE_1LC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_569_02 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LF0LE_1LD0LG_1RB0RF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_569_03 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_1LA0LF_---1LG_0RA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_569_04 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_---1LE_0LF1LF_1LB0LG_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_569_05 : ~halts (TM_from_str "1RB1LD_1RC1RD_0LA0RC_0RG1LE_0LF1LG_0RD---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_569_06 : ~halts (TM_from_str "1RB1LE_0LC0LB_1LD0RB_1RE1LC_1LG0RF_1RD0RE_---0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=0 d1=10 *)
Lemma bec7_569_07 : ~halts (TM_from_str "1RB1LE_0RC1RA_0LD0RB_1LB---_0LG1LF_0LE1LC_0RA1LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat E B C [0] [0] [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_569_08 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1RC_0LE0LD_1RF0RG_1RE0RA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD1LC_0RE0RD_1LF0LG_1LE0LA_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_569_09 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0LC_0LA1LE_1LG1LF_0LE1LA_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_569_10 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RB_0LA---_0RG0LF_1LE0LE_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD1LB_0RA---_0LG0RF_1RE0RE_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_569_11 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RA1LD_1RF0RD_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_569_12 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_1RB1LE_0RC0LF_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_569_13 : ~halts (TM_from_str "1RB1LE_1RC1LB_0RD0RC_1LE0LA_0LF0RA_1LA1LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_569_14 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RE_0LA---_1RF1RE_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RB_1LD0LE_0RA---_1LF1LE_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_569_15 : ~halts (TM_from_str "1RB1LE_1RC1LE_0RD0LA_1LB0RC_0RE1LF_0LB0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_569_16 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RA1LD_1LE0LF_1RC1LG_1LA0LA_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_569_17 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_0LE1LD_1RA0LA_1LG---_1RC0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_569_18 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD0RB_0LE0RF_1RG1LF_0LA1LB_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_569_19 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LG_0LF1LC_1LA0RC_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_569_20 : ~halts (TM_from_str "1RB1LF_1LC0LF_1LD1LB_1LE---_0LF1LE_1RG0LE_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_569_21 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LC1LD_0RE1LA_0RG1RD_1RB---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RC1RD_0LE1RA_0LG1LD_1LB---_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_569_22 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RF0LD_1LA1LB_1RA0RB_1LA1RG_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_569_23 : ~halts (TM_from_str "1RB1LF_1LC1LG_1RD0LB_0LF0RE_0RD1RE_1LA---_0LA1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=01 *)
Lemma bec7_569_24 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_0RG1RF_0RB0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_0LG1LF_0LB0LB_0RD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.
