(* BEC7_057.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 57) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_057_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1LE_1LD0LA_1RF---_0RG0RF_1LG0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_057_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0LE1LG_---1LF_0LA1LE_1RC0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_057_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0LA_0LE1LC_1RC1LF_0LG1LE_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=1 *)
Lemma bec7_057_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD1RC_1LE0LG_0LF0LD_1RB---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B C [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_057_04 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD---_1LB0RA_0LB0RF_1LG1RF_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD---_1RB0LA_0RB0LF_1RG1LF_0LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_057_05 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD---_0RE1RD_1LF1RE_0LA0LF_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LG_1LD---_0LE1LD_1RF1LE_0RA0RF_1RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_057_06 : ~halts (TM_from_str "1RB1LA_1LC0LF_1RD1RC_1LE0RD_0LE0LA_1RG1RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1LD1LC_1RE0LD_0RE0RA_1LG1LF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_057_07 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RC1RD_1LE0RD_0LF1LF_1LF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_057_08 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RG1RD_0RG0LE_0LD1LF_1LD0LA_---0RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_057_09 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LE1RD_---1RC_1LG0LA_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_057_10 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RD1RC_1LE---_0RF0RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LE_0LD1LC_1RE---_0LF0LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_057_11 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD1LC_0LE0RD_0RB1LA_---0LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_057_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE0RA_1LA0LF_1RG---_0LG1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_057_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF0LE_1RB0RA_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_057_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LG0LE_1RF---_0RA1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_057_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_0LF1LC_1RB1RA_0LG1LD_1RE---") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_057_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RA_1LA0LE_0RG1LF_0LG0RD_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_057_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1LD_0LE0RC_1LF1RC_1LG0LA_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_057_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1RB_1LE0LF_0RD0LE_1LG---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_057_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_0LG1LE_0LF0RB_0RC1LF_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_057_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LE_1RA1LE_0LC0RF_0RG0RB_---1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_057_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1LG1LE_0LF0LF_1LD0LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_057_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RB_1RA0LE_1LF1LC_1LD0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_057_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF0LE_0RF0RB_1LF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_057_24 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LC1RD_1RE1RD_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RC1LD_1LE1LD_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
