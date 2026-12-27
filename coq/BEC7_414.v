(* BEC7_414.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 414) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_414_00 : ~halts (TM_from_str "1RB0RA_0LC1RG_---1LD_0LE1LF_1RF0LD_1RA1LD_1RF1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_414_01 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD0RF_1LE0LC_1LF1LC_1RA1LF_---1LB") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_414_02 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD---_1RE0RG_1LF0RA_1RB1LB_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_1LD---_1LE0LG_1RF0LA_1LB1RB_0LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_414_03 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LF1LD_0LE0RG_1LC0LD_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_414_04 : ~halts (TM_from_str "1RB0RA_1LC0LF_0LD1LC_1LE1LG_1RF---_1RA1LF_0RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_414_05 : ~halts (TM_from_str "1RB0RA_1LC0LG_---1LD_1LE0LF_1LF1RD_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_414_06 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LF1LD_0LE---_0RB0LF_1RA0RB_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_414_07 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RE1LD_0LB---_1RF1LE_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_414_08 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0RD1LE_0LF---_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_414_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC1RF_1LB0RD_1RG---_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC1LF_1RB0LD_1LG---_1RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_414_10 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE1LB_0RD0LG_1RA1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_414_11 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LE0LD_1RE---_1LF1RB_1LE0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_414_12 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF0LD_1LE0RF_1RD---_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_414_13 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF1LD_0LE0LG_1RA1LE_1LF0LE_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_414_14 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LG1LD_1RD1LE_1LE0LF_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_414_15 : ~halts (TM_from_str "1RB0RA_1LC0RD_0LE1LD_0LB1LF_1RA1LB_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_414_16 : ~halts (TM_from_str "1RB0RA_1LC0RE_---0LD_1RE1LF_1LF0LG_1LC1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_414_17 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE1LD_0LB0LG_1RA1LE_---0LE_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_414_18 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RF1LD_0LE0LE_1LC0LG_1RA1LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_414_19 : ~halts (TM_from_str "1RB0RA_1LC0RG_0LD0LB_1LE---_1LF1LE_1RG0LD_1LE1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_414_20 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LF1LD_0LE0LG_0LC---_1RA1LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_414_21 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RF0LD_0LE0LD_0RC0RG_1RG---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LF0RD_0RE0RD_0LC0LG_1LG---_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_414_22 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LD0LD_1LE0LF_1RF---_1LG0RB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_414_23 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF0LD_0RE1LE_0LC---_1RG1LC_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_414_24 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0RA_0RB0LE_1LG1LF_1RB---_1LB0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
