(* BEC7_1321.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1321) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1321_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1RC_---0LF_1RG1LF_1RF1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1321_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0RA_0RE0LE_1LA0LF_0LG---_1RC1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1321_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_0RC1LD_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1321_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LF_1LB1LE_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1321_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE1LG_---1LF_0LA1LF_1RF0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1321_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RG_0LE0LA_1RF1LE_---1RG_1LG1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1321_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0LF_0LE1LF_1LA1LC_0LD0RG_---1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1321_07 : ~halts (TM_from_str "1RB1LA_1LA0RC_0LD1RC_1RD0RE_0RF---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA0LC_0RD1LC_1LD0LE_0LF---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1321_08 : ~halts (TM_from_str "1RB1LA_1LC0LC_1RD1LB_1RE0RD_1RF1RG_0LC---_1RA1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1321_09 : ~halts (TM_from_str "1RB1LA_1LC0RB_0LD0RA_1RA0LE_1LF0LG_1LB---_1RD1LE") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1321_10 : ~halts (TM_from_str "1RB1LA_1LC1LD_1LF1LD_1RE0LD_0RE0RB_1LD0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1321_11 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA0LD_1LE1RF_0RB---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=001 *)
Lemma bec7_1321_12 : ~halts (TM_from_str "1RB1LA_1LC1RE_---1LD_1RA0LF_0RA1RC_0LG1LE_1LE0RE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat F A (@nil Sym) (@nil Sym) [0;1;1] [0;0;1] [0;1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1321_13 : ~halts (TM_from_str "1RB1LA_1LC1RG_0RD1RC_1LE1RD_0LF0LE_1RB1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_0LD1LC_1RE1LD_0RF0RE_1LB1RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1321_14 : ~halts (TM_from_str "1RB1LA_1LC1RG_0RE1RD_---1RC_1LF1RE_0LA0LF_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_0LE1LD_---1LC_1RF1LE_0RA0RF_0LC0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1321_15 : ~halts (TM_from_str "1RB1LA_1RC0LE_1LD---_0RE1RD_1LF1RG_0LA0LF_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RE_1RD---_0LE1LD_1RF1LG_0RA0RF_1LE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1321_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE0RA_1LG0LF_1LE---_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1321_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1LA_0LF---_1RB1LG_0RG1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1321_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1RD_0LE---_0LG1LF_0LE1LA_1RB1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_1321_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LG_1LF1LE_0RF0LC_1RA1LC_---0RA") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1321_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1RB1LF_0RF1LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1321_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1RG1LF_0LE---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1321_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1LC1LE_0LF1RC_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1321_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1LE1LC_1LA0RF_1LE0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1321_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_0LF1LC_1RB1LA_1RB1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
