(* BEC7_671.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 671) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_671_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0LE1LD_1LF0LG_1RA0LE_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_671_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0LE1LD_1LF0RC_1LG0RD_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_671_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0RB1LE_0LF0LD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_671_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1RE1LE_0LF1LA_1LD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_671_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1RF1LE_0LG0LC_1LG---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_671_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RE_0LG1LC_0LF0RF_1LA---_1RB1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_671_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1RB1LF_0LG---_1RB1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_671_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_1LA1LE_0LF0RE_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_671_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_1LA1LE_0LF0RE_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_671_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_1RB1LE_0LF1RA_0LG---_0RC1LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_671_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RC_1LD0LE_1LE0LF_1LA0LG_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_671_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1RB_1LE0LF_0RD0LD_1LG---_1RA1LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_671_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA0LE_0RF1RD_0LG0RD_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_671_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA0LE_1LC0RC_1LG0RD_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_671_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1RA1LE_0LC0LF_0RE---_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_671_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1LA1LE_0LG0LF_0RE---_1LD0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_671_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_1LE0RD_0LF0LG_1LF0LA_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_671_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RC_1LE0LE_0RG0LF_1LA1RD_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_671_18 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LB0RG_0RE1RD_1LF1RE_0LA0LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RB0LG_0LE1LD_1RF1LE_0RA0RF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_671_19 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0RG_1RE1RD_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1LD0LG_1LE1LD_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_671_20 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD1RC_1LE1RD_0LA0LE_---0RG_0RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD1LC_1RE1LD_0RA0RE_---0LG_0LD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_671_21 : ~halts (TM_from_str "1RB1LB_1LC---_0RD0RA_1LE1RD_0LF0LE_1RF0RG_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_0LD0LA_1RE1LD_0RF0RE_1LF0LG_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_671_22 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RF1LD_0LE0LB_0RF---_1RG1LF_0LC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_671_23 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD0RC_1RE1RG_1LF0RE_0LF0LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD0LC_1LE1LG_1RF0LE_0RF0RB_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_671_24 : ~halts (TM_from_str "1RB1LC_0LC0RE_1RA1LD_1LE0LA_1LF0RB_0LC1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F B E [1] [0] [1;1] [1;1] 5000%N. Qed.
