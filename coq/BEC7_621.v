(* BEC7_621.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 621) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_621_00 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RD_1RE1RD_1LF0RE_0LF0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LD_1LE1LD_1RF0LE_0RF0RG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_621_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LF0LG_1LA1RG_0RD0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_621_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1LE0LF_1RD1RA_1RA0LG_0LF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_621_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RC0LE_1LF0LE_1RA0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_621_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RE1LF_0LF0RE_1RA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_621_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RD1LD_1LE0LF_1RE1RB_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_621_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1RD_1LE0RC_0LF0LD_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_621_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_1LD1LB_0LE1LA_1RF0LG_0RF1RC_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_621_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA0RD_0LE1RE_1LF0LG_1LC0LE_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_621_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_0RF---_1RA0LG_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_621_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1LA---_1LE0LG_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_621_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LG_0LF1LG_1LG---_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_621_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LG_0LF1LG_1RD---_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_621_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RB0LE_1RF0LG_0LG1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_621_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RD0LE_1LF0LG_0LG---_1RC1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_621_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_0LG1LF_1RA0LE_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_621_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RA0LE_1LF0LG_1LC1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_621_17 : ~halts (TM_from_str "1RB1LA_0RC0LC_1RD0LG_1LE0RD_0LB1LF_1LE1RA_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_621_18 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LA_1LE---_0LF0RE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_621_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RE_1RE1LF_1LC1RC_1LD0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_621_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE---_0LF0LB_1RA0LG_0LC1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_621_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE1LF_0LF1RD_1RC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_621_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LF_1LE---_0LF0LD_1RB0LG_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=1 *)
Lemma bec7_621_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RA_1LD0LE_1LA1LF_0LF1RG_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B C [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_621_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RA_1LE---_1RC0LF_0LD0LG_0LF0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
