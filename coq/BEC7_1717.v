(* BEC7_1717.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1717) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1717_00 : ~halts (TM_from_str "1RB0LG_0LC0LA_0LD1LC_1RE0RF_1RF0RD_0RA0RD_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1717_01 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LE0LD_1LB1LB_1LA---_0RB1RA_1LA0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat G F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1717_02 : ~halts (TM_from_str "1RB0LG_0RC1RG_0RD---_1RE0RF_1RF0LC_1LA0RE_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LG_0LD---_1LE0LF_1LF0RC_1RA0LE_0RA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1717_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_0LE1LB_0RF---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1717_04 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD1LC_0RE---_1RF0LE_0RF1LA_0LE1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1717_05 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LE1RD_0RB0RD_0LE0LA_---0LG_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_1RE1LD_0LB0LD_0RE0RA_---0RG_1RB1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1717_06 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LF0RD_0LG1LB_---1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1717_07 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LE0LD_1RC---_1RG0LF_0RB0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1717_08 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF0LD_1RE---_0RB0LC_1RG0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1717_09 : ~halts (TM_from_str "1RB0RA_0LC0RF_---1LD_1RE1RG_1RF0LE_1RA0RC_0LE1LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1717_10 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RG1LD_1RE1LB_0LF1LB_0LG---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1717_11 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LE1LD_0LC0LG_1RA1LE_0LE0RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1717_12 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LD1LC_1RE0LF_1RA1LE_0LB1LD_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=0011 *)
Lemma bec7_1717_13 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LG1LD_1RB1LE_1LF0LE_1LC1RC_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A B [0] [1] [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1717_14 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LE1LD_1RC0LE_1LF0LC_1RA0RG_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1717_15 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1LG1LF_1RD0RE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1717_16 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD0LG_1LE0LC_1LF1LC_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1717_17 : ~halts (TM_from_str "1RB0RA_0RC1RG_0LD0LB_1LE0LD_1LF1LC_1RA1LF_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1717_18 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0LG_0RF1RF_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1717_19 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RF_1RA1LE_1RG---_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1717_20 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RF1LD_0LE0RG_1LC0LD_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1717_21 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LB1LD_0LE---_1RC1LG_1RA1LF_0RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1717_22 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LC1RG_1LF---_1RA1LF_0RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1717_23 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE1LD_0LB1RF_0LF---_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1717_24 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LF1LD_0LE---_0RB1LE_1RA1LF_1RA1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
