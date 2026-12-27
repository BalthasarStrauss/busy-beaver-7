(* BEC7_732.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 732) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_732_00 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RA1LD_0LE1LF_1LA1RG_1RD0LA_---0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_732_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LB1RD_1LE0RD_0LA0LF_1LG0LF_1LB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_732_02 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LC0RB_0LA---_1LB0RF_1RC0LG_1LF1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_732_03 : ~halts (TM_from_str "1RB1LE_0RC1RB_0LD0RB_0LE---_1RF1LC_1LA1LG_1LE0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_732_04 : ~halts (TM_from_str "1RB1LE_1LC1LG_1LD0LB_0LE1LD_1RF0LE_0RF0RA_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_732_05 : ~halts (TM_from_str "1RB1LE_1LC1RG_1LD1LC_0LE---_1LF0LE_1LA1LF_1RB0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G G [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_732_06 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LC1LD_0LF0RA_1RB1LE_1LE0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_732_07 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LE_1LF1LE_0LC0RA_1LG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_732_08 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RE_1LG0LA_1LF0LG_0LC---_1RB1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_732_09 : ~halts (TM_from_str "1RB1LE_1RC0RE_0RD1LA_1LD0RC_0LF1LA_1LG---_0LB0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_732_10 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0RC_0LB0RG_0LF1RE_0LA1LF_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_732_11 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LG_1RE1LF_---0LD_0LD0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_732_12 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD1RD_1LE1RD_0LE1LA_---1RG_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD1LD_1RE1LD_0RE1RA_---1LG_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_732_13 : ~halts (TM_from_str "1RB1LF_0LC0LB_1RE0RD_1LB1RD_0RF1RG_1LC1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RB_1LE0LD_1RB1LD_0LF1LG_1RC1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_732_14 : ~halts (TM_from_str "1RB1LF_0LC0RG_1LG1LD_0LE---_1RF1LC_1LA0LD_1LF0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_732_15 : ~halts (TM_from_str "1RB1LF_0LC1LF_0LD1LB_1LE1RB_1RD---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_732_16 : ~halts (TM_from_str "1RB1LF_0LC1LF_0LD1RC_0LE1LB_1RA---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_732_17 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LC0LD_1LA0LE_---1LA_1LA0RG_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=01 d1=01 *)
Lemma bec7_732_18 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RE0LD_0LC1RG_1LA0RD_1RF0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LE0RD_0RC1LG_1RA0LD_1LF0LB_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_732_19 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_1LF1RF_1RG0RB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_1RF1LF_1LG0LB_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_732_20 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RE0RB_0RB0RG_1LF1RE_0LA0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_0LE0LB_0LB0LG_1RF1LE_0RA0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_732_21 : ~halts (TM_from_str "1RB1LF_1RC---_0LC0LD_1RE1LD_1RA0RF_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0RC0RD_1LE1RD_1LA0LF_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_732_22 : ~halts (TM_from_str "1RB1LG_0LC---_0RD0RD_1RE0RA_1RF1RD_0LA1RC_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LD0LD_1LE0LA_1LF1LD_0RA1LC_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E G A [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_732_23 : ~halts (TM_from_str "1RB1LG_0LC0LG_---1LD_1RE1LB_1RF1LE_0LD0RF_1RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=01 *)
Lemma bec7_732_24 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LD1LC_1LE1RE_1LA0LC_1LG0RB_1LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat G F F [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.
