(* BEC7_104.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 104) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_104_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LF1LE_0LG1LD_0RC---_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_104_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LG1LE_0LF0RB_0RC1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_104_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LG1LE_0LF0RD_0RC1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_104_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LE_1LA0LE_1LF0RD_1LD0LG_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_104_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA1LE_0LC0RB_0LG0RA_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_104_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_0LG1LE_---0LF_0RC1LF_1LA1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_104_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LE0LE_0RC0LF_1LA1RD_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_104_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1RA1LE_0LC1LF_0RA---_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_104_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_0LE1LD_1LF0LE_1RA1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_104_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1LA1LE_0LG1LF_0RG---_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_104_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RB_1LA0LE_1LF1LC_1LD0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_104_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF1LE_1LG0LA_1LF0LA_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_104_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RA_1RE1LC_0LF0LE_1RB1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_104_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RC_1LF1LE_---0LF_1RD0LG_1LA1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_104_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD1RB_0LE---_0LF1LE_1LG0LF_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_104_15 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LA0RG_0RE1RD_1LF1RE_0LA0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RA0LG_0LE1LD_1RF1LE_0RA0RF_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_104_16 : ~halts (TM_from_str "1RB1LA_1RC1RC_1LD0RE_0RF1RE_---1RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1RD0LE_0LF1LE_---1LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_104_17 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LC0LA_1LE0RE_---1RF_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RC0RA_1RE0LE_---1LF_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_104_18 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LC1LA_1RG1RE_1LC0RF_0RE1RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RC1RA_1LG1LE_1RC0LF_0LE1LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_104_19 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD1RC_1RE---_1LF1RE_0LA0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_0LD1LC_1LE---_1RF1LE_0RA0RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_104_20 : ~halts (TM_from_str "1RB1LB_0LC0LF_1RD1LC_0RD1RE_1LA1LG_1LD---_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_104_21 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD0LC_1LE0RD_0LF1LE_1RC1LA_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_104_22 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_1LE0LF_1RC1LE_1LG1LD_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_104_23 : ~halts (TM_from_str "1RB1LC_0LA1LG_0LD0LG_0LE---_1RF1LD_1RB0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_104_24 : ~halts (TM_from_str "1RB1LC_0LA1RB_1LA0RD_0RE1RC_0RF---_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LB_1RA0LD_0LE1LC_0LF---_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
