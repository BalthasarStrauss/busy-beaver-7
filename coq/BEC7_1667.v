(* BEC7_1667.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1667) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1667_00 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LG1LD_0LE---_1LF0LE_1LC0RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1667_01 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LF1RD_0LD1LE_0LC0LB_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1667_02 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1LE0LD_1RF0LG_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1667_03 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1RB_0LF1RA_0LG---_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1667_04 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LE1LD_1LB0LF_1RF---_1LG0LG_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1667_05 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_0RD1LE_1RB0LF_1LC0LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1667_06 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_0RD1LE_1RB0LF_1RB0LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1667_07 : ~halts (TM_from_str "1RB0RA_0LC1RC_0LG1LD_0LE0LG_0LF---_0RC1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1667_08 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD0LD_1LE0LG_1LF1LC_1RA1LF_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_1667_09 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD---_1LE1LG_1LA1LF_1RD1LG_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1667_10 : ~halts (TM_from_str "1RB0RA_0RC1RG_0LD1LG_1LE0LC_1LF0LC_1RA1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1667_11 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1RG_0RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1667_12 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RE_0RG1LF_---1RG_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1667_13 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB---_1RA1LE_0LB0RG_1RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1667_14 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1RD_0LE1LD_0RB1LG_1RA1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1667_15 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB0LB_1RA1LE_1LG0RE_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1667_16 : ~halts (TM_from_str "1RB0RA_1LC0LG_---1LD_1LE0LF_1RF1RD_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1667_17 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LG0LD_1RE---_1LE0LF_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1667_18 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE---_1LC0LD_1RA1LF_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1667_19 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE1LA_0RB1LE_1LE---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1667_20 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_1RD0LE_---1LB_1RA1LF_0LB0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1667_21 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF1LD_0LE---_1LC0LD_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1667_22 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC0LG_1LB1RF_1RC0LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC0RG_1RB1LF_1LC0RE_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1667_23 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC0RB_1LB1RF_0RD1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC0LB_1RB1LF_0LD1LG_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1667_24 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC1LG_1LB1RF_1RC1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC1RG_1RB1LF_1LC1LC_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
