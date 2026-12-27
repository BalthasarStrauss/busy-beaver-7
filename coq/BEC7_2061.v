(* BEC7_2061.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2061) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2061_00 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LE0LD_1LB1LG_1RA1LC_---0RG_0LB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat C A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=10 d1=1 *)
Lemma bec7_2061_01 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD0RB_1RE0LF_1LG1LF_---0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A B [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_2061_02 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_---0LF_0RG0LG_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2061_03 : ~halts (TM_from_str "1RB0RA_0LC1RC_0LG1LD_0LE0RF_0LF---_1RA1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2061_04 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LE0LD_0LE---_1RF1LG_1RC0RA_1LE0LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2061_05 : ~halts (TM_from_str "1RB0RA_0RC---_0LD0LA_1LE0LC_1RG0LF_0LD0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2061_06 : ~halts (TM_from_str "1RB0RA_0RC---_1LD0LA_1LE0RE_1LG0LF_0LC1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2061_07 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD1LG_1LE1LB_0RF0LB_1RC1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RB_1RD1RG_1RE1RB_0LF0RB_1LC1LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_2061_08 : ~halts (TM_from_str "1RB0RA_0RC0LC_1LD0RE_1LE---_0LF0LB_1LG1LB_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2061_09 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD0RC_0LD1LE_0LF1RA_1RF1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD0LC_0RD1RE_0RF1LA_1LF1RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_2061_10 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RE_1RA1RF_1LG1LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2061_11 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LD0LD_0RE0LC_1RF1RG_1LD1RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1RD0RD_0LE0RC_1LF1LG_1RD1LD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2061_12 : ~halts (TM_from_str "1RB0RA_1LC0LF_0LF1LD_0LE---_0RB1LG_1RA1LF_0RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2061_13 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE0LD_1RC---_0RF0LF_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2061_14 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE1LD_0LB1RF_1RC---_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2061_15 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RC1LD_0LB1LE_1LF---_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2061_16 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_0RF0LF_0LB1LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2061_17 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RC1LB_1RB0LE_1LF---_1LG0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_2061_18 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LF0LD_1LE1LB_1RA0LB_0LA0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_0RF0RD_1RE1RB_1LA0RB_0RA0RG_1LD---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A D (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=3 qL=- d1=011 *)
Lemma bec7_2061_19 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF0LD_1LE0RB_0LC---_1RD0LB_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LG_1RF0RD_1RE0LB_0RC---_1LD0RB_0LA1RG")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 3%nat A D (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2061_20 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF1LD_1RC0LE_1LC0LE_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2061_21 : ~halts (TM_from_str "1RB0RA_1LC1LD_1LF0LD_1LE1RA_1LC0LG_1RA1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2061_22 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RE0LD_1LB---_1RA1LE_0RG1RA_0LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2061_23 : ~halts (TM_from_str "1RB0RA_1LC1LG_0RE0LD_1LB---_1RA1LF_1LE1RA_1RG0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2061_24 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_1LE1LG_1LF1RE_1LA0LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_1RE1RG_1RF1LE_1RA0RA_---0RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.
