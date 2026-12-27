(* BEC7_239.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 239) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_239_00 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1RD1LE_0LG1LF_0LE---_1RA1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_239_01 : ~halts (TM_from_str "1RB0RA_0LC1LD_1RE1LD_1LE1LB_0LF---_0LG1RG_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_239_02 : ~halts (TM_from_str "1RB0RA_0LC1RA_1RG1LD_1RE0LF_---1RF_1LC0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_239_03 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1LG0LF_0LD0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_239_04 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LF_1RG0LF_0LD0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_239_05 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD---_1LE0LF_1RG1LF_1RE0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_239_06 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0LD_1LE0LC_1LF1LC_1RA1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_239_07 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0LF_1RA1LE_0RF0RG_0LC---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_239_08 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RE_1RF1LG_1LC0RA_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_239_09 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RF---_1RA1RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_239_10 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RG_1LF1LE_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_239_11 : ~halts (TM_from_str "1RB0RA_1LC0LF_---1LD_1LE0LE_0RB1LE_1LG1RA_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_239_12 : ~halts (TM_from_str "1RB0RA_1LC0LF_0LE0LD_1RC1LG_0RB1LE_1RA1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_239_13 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LC0LG_1LF---_1RA1LF_1RA1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_239_14 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_1LB---_1RF1LE_0RA0RF_0LB0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_239_15 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RB0LD_1LE1RD_0LF1LE_1RC---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_239_16 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_1RC---_1RG0LF_1LE1LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_239_17 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RD0LD_1LE1LF_1LC0LG_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_239_18 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF1LD_0LE0LG_1RA1LE_1LF0LE_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_239_19 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LE0LD_1LB0LG_1LF0LF_1RA1LE_---0LF") c0.
Proof. solve_bec7_vm 1000%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_239_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB0RD_1LF0LE_1LD0LG_1LC1LD_---1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_239_21 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF0LD_0LE1LG_0RB1LC_1RA1LC_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_239_22 : ~halts (TM_from_str "1RB0RA_1LC1RF_---1LD_1RE1LC_1LG1LF_1RB0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_239_23 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD1LC_0LE0LF_1LF1LE_1RG1RD_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=3 qL=- d1=011 *)
Lemma bec7_239_24 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF0LD_1LE0RB_0LC---_1RD0LB_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_1RF0RD_1RE0LB_0RC---_1LD0RB_1RA1RA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 3%nat A D (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] 5000%N. Qed.
