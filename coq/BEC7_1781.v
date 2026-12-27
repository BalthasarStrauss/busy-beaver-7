(* BEC7_1781.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1781) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1781_00 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB1LF_1RA1LE_0RG---_0RE0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1781_01 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LG0LD_1RE---_0LF0RC_1LC1LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1781_02 : ~halts (TM_from_str "1RB0RA_1LC0LF_---0LD_1LE0LG_0RB1LE_1RA1LF_1RG1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1781_03 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB---_1RA1LG_0LB0RE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1781_04 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RC1LD_0LE1LE_0RB0LG_1RA1LF_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1781_05 : ~halts (TM_from_str "1RB0RA_1LC0LG_---1LD_0LE1RB_1RF1LE_1RE1RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1781_06 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LF1LD_0LE---_0RB1LF_1RA1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1781_07 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE1RD_0RB1LE_0LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1781_08 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RD1LD_0LE1LF_0RB1LE_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1781_09 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE1LD_0LE---_0RB1LF_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1781_10 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF0LD_1LE1LF_1RE0RB_---1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1781_11 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF1LD_0LE---_1RC1LF_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1781_12 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LD1LA_1LD0RE_1LE1LF_0LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1781_13 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF0LD_1LE---_1RE1RF_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1781_14 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF1RD_1LE1LD_1RF---_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1781_15 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE1LD_1RE---_0LF0RE_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1781_16 : ~halts (TM_from_str "1RB0RA_1LC0RC_0LE0LD_0RB0LG_1LF0LD_1RA1LE_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1781_17 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LF1LD_0LE1LG_1LC0LE_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1781_18 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RF1LD_0LE---_1LB0RG_1RA1LF_0LD1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1781_19 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1LE0LC_1LF1LG_1RA1RF_0RG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_---0RD_1RE0RC_1RF1RG_1LA1LF_0LG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_1781_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB1LD_1LE0LF_1RC---_1LG0LF_1LC1LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat G A B [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1781_21 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG1LD_1RE---_1LC1LF_1LE0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1781_22 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RG1LD_0LE---_1LF0LE_1LB1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1781_23 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LE1LD_0LC0LF_1RA1LE_0RG1LF_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1781_24 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LA0LD_1LB0LD_1RB0RF_0LC1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LE_1RA0RD_1RB0RD_1LB0LF_0RC1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.
