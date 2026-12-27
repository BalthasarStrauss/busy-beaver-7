(* BEC7_439.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 439) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_439_00 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LA_1LF0LG_1RD0LE_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_439_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RE---_1LA1LF_1LG0LF_0LD1RE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_439_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_1LG0LD_0LE---_1RF1LD_1LA0RF_0RF0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_439_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LB0LE_1RF0LG_1RB1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_439_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LC0LE_1LG0LF_---1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_439_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LE_1LC0LF_---1LG_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_439_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LE_1LF1LG_1RA0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_439_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_0LF---_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_439_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LG_0LF1LG_0RB---_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_439_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_---1LF_1LG0LE_1RA0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_439_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_1RA0LD_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_439_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LA0LE_1RA0LF_0LG1LE_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_439_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LB0LE_1LF0LG_1LA0RC_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_439_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LF_1LA0LC_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_439_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RA0LE_1LF0LG_1RA1RE_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_439_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RB0LE_1LC0LF_0LG0RF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_439_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_1LG1LF_1LA0LE_1RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_439_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_0LB0LG_0LF1LG_---1RA_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_439_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_0LC0LF_1RB1LA_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_439_19 : ~halts (TM_from_str "1RB1LA_0LC1RD_0LB1LA_1RE1RG_1LF---_0RG1RF_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC1LD_0RB1RA_1LE1LG_1RF---_0LG1LF_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_439_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LF_1LE---_0LG1RC_0RA1LD_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_439_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RA_0LE---_1RF1LD_1LG0LD_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_439_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RC_1LE---_0LG1LF_1LD1LG_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_439_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RC_1RC1LE_0LF0LD_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_439_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RE_1LE---_0LG1LF_1LG1LC_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.
