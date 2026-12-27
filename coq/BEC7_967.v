(* BEC7_967.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 967) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_967_00 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0RG_1RA1LE_0LB1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_967_01 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LD1LD_0LE0LG_1LF1LG_1RA1LF_---0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0011 *)
Lemma bec7_967_02 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1LE---_1LF1RC_1RB1LG_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_967_03 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LC0LF_0RB0RD_1LD0LG_---1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_967_04 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_0RG0RG_---0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_967_05 : ~halts (TM_from_str "1RB0RA_0LC1RG_---1LD_0LE1LF_1RF0LD_1RA1LD_1RC1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_967_06 : ~halts (TM_from_str "1RB0RA_0RC0LG_1LB0LD_1LE---_1RF1LC_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_967_07 : ~halts (TM_from_str "1RB0RA_0RC0LG_1LB1RD_1RE0RF_1LF0RA_---1LB_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_1RB1LD_1LE0LF_1RF0LA_---1RB_0RB1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_967_08 : ~halts (TM_from_str "1RB0RA_0RC0RA_0LD1LE_1LE---_1LF0LC_1RG0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_967_09 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD0LG_1LE0LD_1RF1LC_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_967_10 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0LG_1LE0LC_1LF1LC_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_967_11 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RF_1RA1LE_1RF1LG_---0RE") c0.
Proof. solve_bec7_vm 1000%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_967_12 : ~halts (TM_from_str "1RB0RA_1LC0LG_---1LD_0LE1LB_1RF1LE_1RC1RB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_967_13 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_0RB1LD_1RE1LF_---1RD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_967_14 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LG1LD_0LE---_0RF1LE_0LB0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_967_15 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF1LD_0LE1LA_1RC---_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_967_16 : ~halts (TM_from_str "1RB0RA_1LC1LG_1LF0LD_1LE---_1LC0LG_1RA1LF_0LE0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_967_17 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD0LC_0RE0RG_1LD1RF_1RG---_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0RD0RC_0LE0LG_1RD1LF_1LG---_1RB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C D [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_967_18 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RG1LD_0LE---_1LF0LE_1LC1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_967_19 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LE1LD_0LC0LF_0RD1LG_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_967_20 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LG0LD_1RE0LA_1LF---_1LB0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_967_21 : ~halts (TM_from_str "1RB0RA_1RC0LE_0LC1LD_1LF1LE_0LB0RG_1RA1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_967_22 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0LE_1RB1LE_1LF1LC_1RA1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_967_23 : ~halts (TM_from_str "1RB0RB_0LC0RB_1RE1LD_0RA0LF_1RB1LE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_967_24 : ~halts (TM_from_str "1RB0RB_0LC0RC_1RE1LD_1RB0LD_1LE1RF_0RG1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0LC_1LE1RD_1LB0RD_1RE1LF_0LG1LA_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.
