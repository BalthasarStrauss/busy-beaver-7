(* BEC7_1475.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1475) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1475_00 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_1RC0LB_1RA1LE_0LG0RE_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1475_01 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1RD_0LE1LD_0RB1LE_0RB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1475_02 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE1RD_0LE1LD_0RB1LF_---1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1475_03 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF0RD_0LF1LE_1LD---_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1475_04 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE1LD_1RE---_0LF1LF_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1475_05 : ~halts (TM_from_str "1RB0RA_1LC1LE_1RA0LD_1LE1LA_0LF1LE_1RC1LG_---0LC") c0.
Proof. solve_bec7_vm 1000%N 4%nat E A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1475_06 : ~halts (TM_from_str "1RB0RA_1LC1LG_1LE0LD_1LB0LB_1RF---_1RA1LF_1RC1RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1475_07 : ~halts (TM_from_str "1RB0RA_1LC1LG_1LF0LD_1LE---_1LC0LG_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1475_08 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB0LD_1RD1LE_---0RF_1LG0LF_0LC1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G A B [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1475_09 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE0LF_1RA1LC_1LB0LG_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=001 *)
Lemma bec7_1475_10 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LB_1RA0RF_0RB0LB_0LE1LG_1LF---") c0.
Proof. solve_bec7_vm 1000%N 2%nat F A A [1] [0] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1475_11 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RD1LB_1RA1LE_0LF0LF_0LC1LF_---1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1475_12 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RF1LD_0LE0LB_1LC0LD_1RA1LF_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1475_13 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RF1LD_1RD1LE_1LB0LE_1RA1LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1475_14 : ~halts (TM_from_str "1RB0RA_1RC---_1LD0RB_1LE0RD_0LE1LF_1LG1RA_0RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC---_1RD0LB_1RE0LD_0RE1RF_1RG1LA_0LF1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1475_15 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD---_0LE1LD_1LF0LE_1RG1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1475_16 : ~halts (TM_from_str "1RB0RA_1RC1RC_1LD0RG_1LD0LE_1LF1LE_1RG0LD_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1475_17 : ~halts (TM_from_str "1RB0RA_1RC1RF_0LD0RG_1LB0LE_1LF1LE_1RG0LD_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1475_18 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0LE_1LE0LD_1RA0RF_1LF1LC_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1475_19 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD1RC_0RE0LD_1RB1LF_1LG---_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RF_1RD1LC_0LE0RD_1LB1RF_1RG---_1RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1475_20 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD0LA_1LE1RC_1RB0LF_1LD0LE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0LG_1LD0RA_1RE1LC_1LB0RF_1RD0RE_---1LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1475_21 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD0RB_1LE---_1LC0LF_1RA0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1475_22 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0RE1LC_0RG1RF_1RD0RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0LE1RC_0LG1LF_1LD0LA_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1475_23 : ~halts (TM_from_str "1RB0RC_0RC1RF_1LD1LA_0LE0LD_0RA1RC_1RC0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1LF_1RD1RA_0RE0RD_0LA1LC_1LC0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1475_24 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RD1RC_1LE0RD_0LE0LF_1RA1LF_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LG_1LD1LC_1RE0LD_0RE0RF_1LA1RF_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
