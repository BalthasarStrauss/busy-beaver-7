(* BEC7_1379.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1379) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1379_00 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LF0LE_1LA0LG_0RG0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1379_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LG_1LF1LG_1RA1LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1379_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0RF_1LF1LG_1LA0LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1379_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LA_1LF1LG_1RD0LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1379_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LC_1LF0LG_1RA1RC_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1379_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LG_1LA0LF_1LE1LD_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1379_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RE1LG_0LE1LF_1LA0LD_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1379_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RD0RC_1RE---_1LF0LG_1LA1LG_0LE0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1379_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_1LF1LD_1LE1LG_1RA0LC_0RG---_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1379_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_0RB---_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1379_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_0RB1LF_1LA0LG_---1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1379_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1LC1RA_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1379_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1RA---_1LG0LG_0RA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1379_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1RC1LF_1LG0LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1379_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0RC_1LF0LG_1LA1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1379_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0RC_1LF0LG_1LC0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1379_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RA0LE_1LC0LF_1LG1LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1379_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_---1RA_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1379_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RC0LE_1LA0LF_1LG1LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1379_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_1LG1LF_1RA0LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1379_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_0LC0LG_0LF1LG_---1RA_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1379_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RE_1LE1LF_0LF1RB_1LA0LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1379_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE1LB_0LG0LF_1LC---_1RB0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1379_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE1LF_0LF1RB_1LG0LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1379_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LF_1RE---_0LC1LG_0LG1LF_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
