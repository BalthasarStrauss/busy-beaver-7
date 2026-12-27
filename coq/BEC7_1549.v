(* BEC7_1549.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1549) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1549_00 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_0LF1RG_1RC---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1549_01 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RG_---1LF_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1549_02 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB0LG_1RA1LE_---1RA_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1549_03 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LG0LD_1LE1LC_0RB1LE_1RA1LF_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1549_04 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE0LD_1LB---_1RA1LE_0LB1RG_1LG0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1549_05 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RF0LD_1LE1LG_0RB1LE_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1549_06 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RG1LD_1RE---_0RG1LF_0LB0RE_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1549_07 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LF1LD_0LE---_0RB1LE_1RA---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1549_08 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RB1LD_0LE1LC_0LF1LC_1RA---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1549_09 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RE0LD_1LB---_1RE1LF_1LE1RA_0LD0RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1549_10 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF1LD_0LE---_1LC0LG_1RA1LF_0LE0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1549_11 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LG0LD_0LE1RG_0LF---_1RA1LF_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1549_12 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LD1RC_0RE0LD_1LC1LA_1RG1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LF_1RD1LC_0LE0RD_1RC1RA_1LG1LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1549_13 : ~halts (TM_from_str "1RB0RA_1LC0RG_---1LD_1RC0LE_1LF0LD_1LG1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1549_14 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LG0LD_1RE---_1LE0LF_1RA1LF_0LE0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1549_15 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RF1LD_0LE---_1LB0LE_1RA1LF_---1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=01 d1=01 *)
Lemma bec7_1549_16 : ~halts (TM_from_str "1RB0RA_1LC1LG_0RE0LD_0LC---_1LF0RB_1LB1RF_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_0LE0RD_0RC---_1RF0LB_1RB1LF_0LF1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1549_17 : ~halts (TM_from_str "1RB0RA_1LC1LG_0RE0LD_1LB---_1RE1LF_1LE1RA_1RG0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1549_18 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF0LD_0LE0LG_1RF---_1RA1LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1549_19 : ~halts (TM_from_str "1RB0RA_1LC1RC_0LD0RB_0LF1LE_1LD0RC_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1549_20 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD1RE_1LE1RD_0RF0LE_0LD1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RF_1RD1LE_1RE1LD_0LF0RE_0RD1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1549_21 : ~halts (TM_from_str "1RB0RA_1RC0LG_0LC1LD_1RF0LE_0LB0RF_1RA1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1549_22 : ~halts (TM_from_str "1RB0RA_1RC1RA_1RD0LD_1LE1LC_1LF1RC_1LG1LE_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=0 d1=001 *)
Lemma bec7_1549_23 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RE_1RF1LE_1LC0LE_0RC0RA_---0RF") c0.
Proof. solve_bec7_vm 1000%N 4%nat E A B [0] [1] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1549_24 : ~halts (TM_from_str "1RB0RB_1LC0LF_1RD0LC_0RE1RD_1LB1RA_1RG0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RF_1LD0RC_0LE1LD_1RB1LA_1LG0LC_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.
