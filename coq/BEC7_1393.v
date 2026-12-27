(* BEC7_1393.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1393) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1393_00 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD0RD_1LA1LD_1LA0RE_0LG0RF_1LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1393_01 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RC_1RD1LE_1LG0LA_0LB0RF_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1393_02 : ~halts (TM_from_str "1RB0LF_1RC0LG_1RD1LC_0LE0RD_1RC1RF_1LB0LA_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1393_03 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LF1LE_1LA0LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1393_04 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1RE_1LA1LG_0LE1LE_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1393_05 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD0RC_0LE1LA_1LF---_1RG0LF_0RG1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1393_06 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD0RG_1LE0RD_0LE0LF_1LA0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_0LD0LG_1RE0LD_0RE0RF_1RA0LB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1393_07 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RG_1LE0RD_0LE0LF_1LA0RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_0LD1LG_1RE0LD_0RE0RF_1RA0LB_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1393_08 : ~halts (TM_from_str "1RB0LG_0LC0RD_---1RD_0RE1RA_1RF0LB_1LA1RE_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_---1LD_0LE1LA_1LF0RB_1RA1LE_1RF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1393_09 : ~halts (TM_from_str "1RB0LG_0LC1LB_1LD1RC_1RE1LA_1RF0LE_0RF1RC_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1393_10 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1LC1LA_1RF0LD_1LB0RF_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1393_11 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RG1LD_1LE1LB_1LA---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1393_12 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RE0LD_1LB0LC_0RA1RF_0RA1RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_0LE0RD_1RB0RC_0LA1LF_0LA1LC_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1393_13 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RC_0RF1LE_1RF0LA_0LA1LF_0LB1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1393_14 : ~halts (TM_from_str "1RB0LG_1RC0LB_0LD0RC_0RA1LE_1RF1LA_1RC1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1393_15 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE1LF_---1LC_0LA0RD_0LF1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1393_16 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE1LF_0RE1LF_0LA0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1393_17 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE1RC_---0LF_1RG1LE_1LA0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1393_18 : ~halts (TM_from_str "1RB0RA_0LB0RC_1LD0LG_1LE---_1RF0LF_1RC1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1393_19 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LF0RE_0RD1LG_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1393_20 : ~halts (TM_from_str "1RB0RA_0LC0LG_0RD1LD_0LE0LB_1LF1LB_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1393_21 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LD1LB_0LE1LF_1RC---_1RA1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1393_22 : ~halts (TM_from_str "1RB0RA_0LC0RB_1LF1LD_1LE---_0LB1RE_1RA1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1393_23 : ~halts (TM_from_str "1RB0RA_0LC0RF_1RA1LD_0LE1LC_1RC0LD_1RG0RE_---1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1393_24 : ~halts (TM_from_str "1RB0RA_0LC1LD_1RG1LD_1RE1LB_0LF1LE_0LG---_1RA1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
