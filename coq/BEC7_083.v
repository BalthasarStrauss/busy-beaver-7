(* BEC7_083.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 83) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_083_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RB_1LE1LA_0LD0LF_0LG---_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_083_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RC_1LE0RE_0LF0RE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_083_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_1LE0LG_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_083_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1RC_0LG0LF_1RC1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_083_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1RC_1RF0LF_1LG1LF_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_083_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1RF_---0LF_1RG1LF_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_083_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1RG_---0LF_1RC1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_083_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0LE0LG_0RF0LF_1RG---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_083_08 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0RC0LE_1RE1LF_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_083_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0RC1LE_1LD0LF_---1LG_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_083_10 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LE_0LF1LE_1RG---_0LG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_083_11 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_0LG0RF_0LA1LF_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_083_12 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE1LG_---1RF_0LA1LF_1RF0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_083_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LE_0LF1LE_1LG---_0RA1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_083_14 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LF_0LG1LF_0LA1LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_083_15 : ~halts (TM_from_str "1RB1LA_0RC0RE_0RD1LD_0LE---_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_0LD1RD_0RE---_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_083_16 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD0RC_0LD1LA_1LF1RG_1LE---_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD0LC_0RD1RA_1RF1LG_1RE---_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_083_17 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LA1LD_1LE0LF_0RB---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_083_18 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LG0LD_1RE---_0RB0RE_1RE1LF_0LF0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_083_19 : ~halts (TM_from_str "1RB1LA_1LC0RB_0LC0LD_0RE1LA_1RF---_0RG1RD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LB_0RC0RD_0LE1RA_1LF---_0LG1LD_0RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_083_20 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RC1RD_0LF1LE_0LD1LA_1RA1LG_0LE---") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=1 d1=01 *)
Lemma bec7_083_21 : ~halts (TM_from_str "1RB1LA_1LC0RD_1RA1LB_---0RE_1LG1RF_1RE1RA_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_1LA1RB_---0LE_1RG1LF_1LE1LA_1LB0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F G G [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_083_22 : ~halts (TM_from_str "1RB1LA_1LC1LE_0LA1LD_1LE0LG_1RF0LE_0RF0RB_---1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_083_23 : ~halts (TM_from_str "1RB1LA_1LC1LE_0LA1LD_1LE1LG_1RF0LE_0RF0RB_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_083_24 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_1LE0RA_1RD---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.
