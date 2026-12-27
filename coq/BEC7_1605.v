(* BEC7_1605.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1605) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1605_00 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RE1LG_1RA1LF_1LE0LF_---1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=0011 *)
Lemma bec7_1605_01 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_0LB1LF_1RB---_1LG0LF_1LC1LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A B [0] [1] [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1605_02 : ~halts (TM_from_str "1RB0RA_0LC1RG_1RA1LD_1LE---_0LF0LF_0LG1LF_1RC1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1605_03 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1LF0LF_1RC0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1605_04 : ~halts (TM_from_str "1RB0RA_0RC0LF_1RD0LB_1RE0RG_1LF0RA_0LB1LB_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1LD0RB_1LE0LG_1RF0LA_0RB1RB_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1605_05 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD---_1LE0LG_1LF1LC_1RA1LF_0LD0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1605_06 : ~halts (TM_from_str "1RB0RA_0RC1LF_0LD1LG_0LE1RF_0LF1LC_1LB0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1605_07 : ~halts (TM_from_str "1RB0RA_1LC0LD_0RD0LC_1RE1RG_1LG1RF_0RB---_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RD_0LD0RC_1LE1LG_1RG1LF_0LB---_1LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1605_08 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0LG_0RE1LF_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1605_09 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LF1LD_0LE0RG_1LC0LD_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1605_10 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RF_1RA1LE_0RG---_1LE0LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1605_11 : ~halts (TM_from_str "1RB0RA_1LC0LF_0LG1LD_1RD0LE_0RB1LE_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 1000%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1605_12 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RB1LD_0LE1LG_0RB1LE_1RA1LF_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1605_13 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LD1LC_1RD1LE_---1LF_0RB1RD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1605_14 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RB1LD_0LE---_0RF1LE_1LB0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1605_15 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RD1LD_0LB1LE_1RF---_1RA1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=11 d1=1 *)
Lemma bec7_1605_16 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LD0LD_0LE1RD_0LF0RC_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1605_17 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF0RD_0LF1LE_1LD---_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1605_18 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE1RE_0RB1LE_0RD---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1605_19 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE1RE_0RB1LE_1RD---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1605_20 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF1LD_0LE---_1LC0LD_1RA1LF_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1605_21 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LD1LA_1LE0RD_1LE0LF_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1605_22 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF1LD_0LE---_1RA1LE_1LG0LE_1LF1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E A B [0] [1] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1605_23 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE0LD_1RA1LD_1LF0LC_0LG---_1LG0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1605_24 : ~halts (TM_from_str "1RB0RA_1LC1LE_0LD1LC_1RA1LD_---0RF_1LG1RF_0LC0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
