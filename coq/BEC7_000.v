(* BEC7_000.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 0) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_000_00 : ~halts (TM_from_str "1RB---_0LB1LC_0LD0RF_1RE1LB_1RC0LG_0RC0LG_1LE1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_000_01 : ~halts (TM_from_str "1RB---_0LC0LB_1RD1LC_1RG0RE_0RF1RE_1LB1RF_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1LD1RC_1LG0LE_0LF1LE_1RB1LF_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=1 *)
Lemma bec7_000_02 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0LD_1LE0LD_0LF1LC_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_000_03 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RC_0LD1RE_0LF1RG_1RC1LE_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD0LC_0RD1LE_0RF1LG_1LC1RE_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_000_04 : ~halts (TM_from_str "1RB---_1LC0LG_0LE1LD_0LB1RG_1LF1LA_1RC1LE_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E G D [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=0 d1=01 *)
Lemma bec7_000_05 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RG_1LA1LD_1LB0LF_1LE0LC_0RC0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat E G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_000_06 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_0RF0LE_1RD0LE_1LG1RA_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LB_0LF0RE_1LD0RE_1RG1LA_0RG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_000_07 : ~halts (TM_from_str "1RB---_1RC1LC_1RD0LF_1LE0RG_0LA1LE_1LC1LB_0RD0LA") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_000_08 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1LD0LC_1RG0LF_1LC1RF_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [0;0;1] [0;0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_000_09 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RG_0RB1RF_1LB0RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LG_0LB1LF_1RB0LD_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_000_10 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA---_1RB0RF_1RG1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA---_1LB0LF_1LG1LB_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_000_11 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RE0LD_0LC0RA_0RF1RC_1RG---_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LE0RD_0RC0LA_0LF1LC_1LG---_1RA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_000_12 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1LE_0RE1RF_1RG0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1RE_0LE1LF_1LG0LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_000_13 : ~halts (TM_from_str "1RB0LA_1LC1LB_0RE1LD_1LA1RE_1RD0RF_1RG0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RB_0LE1RD_1RA1LE_1LD0LF_1LG0LD_0LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_000_14 : ~halts (TM_from_str "1RB0LA_1RC0RE_1RD0RC_0LE0RB_---1LF_1RA1RG_0LA1LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_000_15 : ~halts (TM_from_str "1RB0LB_1LC1RA_---0LD_1LA0LE_1LF0LF_1RG1LE_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_000_16 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LA0LD_1RE1LF_1RC---_0LE1LF_0RB1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_000_17 : ~halts (TM_from_str "1RB0LD_0LC1LE_0LA1RD_1LA0LG_1RF1LE_0RB0RF_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=11 *)
Lemma bec7_000_18 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD1RG_0LE1LF_---1LF_1LB0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F G C [0;1] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_000_19 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LA0RD_1RC1RD_0LA1LC_1LE1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1RA0LD_1LC1LD_0RA1RC_1RE1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_000_20 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD1RF_1RA1LD_0RC0LD_0RC0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD1LF_1LA1RD_0LC0RD_0LC0LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_000_21 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RB_1LF0LE_0LA1LC_0LA---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LB_1RF0RE_0RA1RC_0RA---_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_000_22 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD1LA_1RE---_0LC0RE_1LG0LB_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_000_23 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RG_1LE0RD_0LE0LA_1LA0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_1LD0LG_1RE0LD_0RE0RA_1RA0LG_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_000_24 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA0LD_1LB1LF_0RB0RA_1LA---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
