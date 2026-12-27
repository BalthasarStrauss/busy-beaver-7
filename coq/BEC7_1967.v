(* BEC7_1967.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1967) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1967_00 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB1LF_1RA1LE_0RF0RG_0RE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1967_01 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0LF_1RA1LE_0RF1RG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1967_02 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RD1LB_1RG0LE_1RA1LE_1LC0RD_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1967_03 : ~halts (TM_from_str "1RB0RA_1LC0LG_---1LD_0LE1RB_1RF1LE_1LB1RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1967_04 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LD1LC_1RE1LF_1LF1RB_---1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1967_05 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LF1LD_0LE---_1RE0LF_1RA0RB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1967_06 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE0LD_1LB---_1LF1LC_0RF1RA_0LD1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1967_07 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF0LD_1LE1LF_1RE0RB_---1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1967_08 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC1LF_1LB0RD_0RG---_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC1RF_1RB0LD_0LG---_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1967_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF0LD_1LE0LE_1LC1LG_1RA1LF_1RC---") c0.
Proof. solve_bec7_vm 1000%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1967_10 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LE1LD_1RB0LG_1LE0LF_1RA1LF_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1967_11 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF1LD_0LE---_1RD1RF_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1967_12 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LF1LD_0LE1RB_1LB0LG_1RA1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1967_13 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RG0LD_1RE1RB_1LF---_1LB0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1967_14 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE1LD_0LB0LB_1RA1LG_0LD1LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1967_15 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RF1LD_0LE0LB_1LC0LG_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1967_16 : ~halts (TM_from_str "1RB0RA_1LC0RG_0LE0LD_1RE---_1LE0LF_1RA1LF_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=011 *)
Lemma bec7_1967_17 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF0LD_1LE0RB_0LC---_1RD0LB_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LG_1RF0RD_1RE0LB_0RC---_1LD0RB_0LA0LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A D (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1967_18 : ~halts (TM_from_str "1RB0RA_1RC1LD_1RD0LG_0LE0RA_0LG0LF_---1LB_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1967_19 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0RA_1LG0LE_1LG1LF_0LC---_1LB0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1967_20 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0LE_1LF0LE_1LG1LC_1RA1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1967_21 : ~halts (TM_from_str "1RB0RB_0LC1RD_1RA1LC_0RF1RE_0LE1RB_1LE0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LD_1LA1RC_0LF1LE_0RE1LB_1RE0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1967_22 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1RC_0LE0LD_1RE1RF_0LG---_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1LC_0RE0RD_1LE1LF_0RG---_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1967_23 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LG0LD_0LE---_1RF0LG_1RD1RA_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1967_24 : ~halts (TM_from_str "1RB0RB_1LC0RG_---0LD_0LE1LD_1RF1LE_1RG0RF_1LB1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
