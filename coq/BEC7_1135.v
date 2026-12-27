(* BEC7_1135.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1135) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1135_00 : ~halts (TM_from_str "1RB0RA_1LC0LD_0RE1LD_0LB0RG_1LF1LE_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1135_01 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1LF0LB_1RA1LG_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1135_02 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0LG_0RE1LF_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1135_03 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RE_1RG1LF_1RA1LF_---1LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1135_04 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RG1RD_0RG1LE_---1LF_0LB0RD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1135_05 : ~halts (TM_from_str "1RB0RA_1LC0LG_---1LD_0LE---_1RF1LE_1RE1RB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1135_06 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE1LD_0LB1LF_0LF---_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1135_07 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RE0LD_1LB---_1RA1LF_1LE1RA_0LD0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1135_08 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE1LE_0RB1LE_1RE---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1135_09 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF1LD_0LE0RB_1RC1LF_---1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1135_10 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RG1LD_0LE---_0LF1LF_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1135_11 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LE1LD_1RB0LG_1LE0LF_1RA1LF_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1135_12 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF1LD_0LE---_0RA1RF_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1135_13 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF1LD_0LE0LE_1LC0LD_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1135_14 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_0LE0LB_1LC0LG_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1135_15 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RA0LD_1LE0LF_0LB---_1LG0LG_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1135_16 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RD1LC_1LF1LE_1RB0LD_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1135_17 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LE1LD_0LC0LE_1RA0LG_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1135_18 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LC1LD_1LF0LE_0LB0RF_1RA1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1135_19 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RD_0LF0LE_---1LC_1LG0LF_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1135_20 : ~halts (TM_from_str "1RB0RA_1RC1RA_1RD---_1RE1RD_1LF1LB_0RD1LG_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_1LD---_1LE1LD_1RF1RB_0LD1RG_1RF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1135_21 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD1RC_0LE0LD_0LF1LE_1RG1RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RF_1RD1LC_0RE0RD_0RF1RE_1LG1LA_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=01 *)
Lemma bec7_1135_22 : ~halts (TM_from_str "1RB0RB_0RC0RF_1LC0LD_1LE1LF_1RA1LD_0LG0RB_1LB---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1135_23 : ~halts (TM_from_str "1RB0RB_1LC1LB_1RD0LC_0RD0RE_1LF1RE_1LA1LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1135_24 : ~halts (TM_from_str "1RB0RB_1LC1RA_1RD0LC_0LE0RG_0RB0RF_1LB0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1LD0RC_0RE0LG_0LB0LF_1RB0LA_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
