(* BEC7_891.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 891) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_891_00 : ~halts (TM_from_str "1RB0RA_0LC0RD_1LD1LB_1LE1RB_1LF---_1RG0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_891_01 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LF0LD_1LE1LG_0RB0LC_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A B [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_891_02 : ~halts (TM_from_str "1RB0RA_0LC0RG_0LE0LD_1LC0RB_0LF---_1RG1LG_1LF0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_891_03 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RG1LD_1RE1LB_0LF1LB_0LG---_1RA1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_891_04 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RD1LB_0LE0LG_1RA1LD_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_891_05 : ~halts (TM_from_str "1RB0RA_0LC1LG_1LE1LD_0LE0LF_0LF---_1RA0RB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_891_06 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_---0LF_1LC0LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_891_07 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1RD_0LE1LD_1RC1LF_1LG1LD_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_891_08 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RF_1LE0LG_1LF1LC_1RA1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_891_09 : ~halts (TM_from_str "1RB0RA_0RC0LF_1RD1RG_1RE1RD_1LB0RD_0LB1LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1LD1LG_1LE1LD_1RB0LD_0RB1RE_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_891_10 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD---_1RE0RD_1LF0RA_1RD1LG_0LG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LF_0RD---_1LE0LD_1RF0LA_1LD1RG_0RG1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_891_11 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0RE_1LE0LD_1LF1LC_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_891_12 : ~halts (TM_from_str "1RB0RA_0RC1LF_0LD---_0LE0LC_1RF1LC_1LG0RF_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_891_13 : ~halts (TM_from_str "1RB0RA_1LB1LC_1LD1RC_1LE0LE_1RF1LE_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_891_14 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_1LF---_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_891_15 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LF1LD_0LE0RG_1LC0LD_1RA1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_891_16 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RF_1RA1LE_1RG1RA_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_891_17 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LD1RD_1RA1LE_1LG1LF_0LB0RD_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_891_18 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB---_1RA1LE_1RG0RC_0LG0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_891_19 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF0LD_1LE---_1LC0LG_1RA1LF_0LE0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_891_20 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG1RD_1LG0LE_0LD1LF_0LC---_1RB1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_891_21 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LE0LD_1RE0LG_1LE0LF_1RA1LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_891_22 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF1LD_1LE---_1RF---_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_891_23 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RC1LD_0LE1LF_1LB0LE_1RA1LF_---1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_891_24 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD0LC_1RE0RF_0RD1RA_1LB1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0RD0RC_1LE0LF_0LD1LA_1RB1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
