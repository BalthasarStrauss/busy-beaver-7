(* BEC7_2010.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2010) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2010_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LG_0LE1LD_1RA0LF_---1LE_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2010_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LG_0LE1LD_1RA0LF_---1LE_0RD0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_2010_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LG_1RA1LE_0LG1RF_---1LA_0LC1RF") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2010_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_1RB1LE_0LF1LA_0LG---_0RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2010_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LB_0LE0LG_1LF1LD_1LA0LD_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2010_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LF1LE_0LF1LD_0RC1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2010_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LG1LE_0LF1RC_0RC1LF_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2010_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LF1LE_0LC0LC_1RA---_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2010_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_0LE1LD_1LF0LE_1RA0LG_---0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2010_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG0LE_1RG0LF_1RG---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2010_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LE_1LF0RE_0RF1RD_1LA1LG_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2010_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1LA1LE_0LF0LC_1LG0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2010_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RC_1LG1LE_0LD0LF_0RE1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2010_13 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA0RC_1LF0LE_0RD0LE_1LG---_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2010_14 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA0RC_1RF1LE_1LF---_1LB0LG_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2010_15 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA0RG_0RE1RD_1LF1RE_0LA0LF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RA0LG_0LE1LD_1RF1LE_0RA0RF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2010_16 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA1RG_0RE1RD_1LF1RE_0LA0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RA1LG_0LE1LD_1RF1LE_0RA0RF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2010_17 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1LE_0LC---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1RE_0RC---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_2010_18 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1LF_1LE---_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1RF_1RE---_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2010_19 : ~halts (TM_from_str "1RB1LA_1RC0RG_0RD1RG_1RE---_1LF1RE_0LA0LF_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_0LD1LG_1LE---_1RF1LE_0RA0RF_0RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=00 d1=11 *)
Lemma bec7_2010_20 : ~halts (TM_from_str "1RB1LB_0LC1RF_0LG0LD_1LE1LD_1RB1LG_0RA0RF_---0LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat D F B [0;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_2010_21 : ~halts (TM_from_str "1RB1LB_1RC0RE_1LD1RE_1LA0LD_1RB0RF_1RC1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LE_1RD1LE_1RA0RD_1LB0LF_1LC1RG_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2010_22 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD1RB_0RE0LD_1LC1RE_1RG1RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LF_1RD1LB_0LE0RD_1RC1LE_1LG1LA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_2010_23 : ~halts (TM_from_str "1RB1LB_1RC1LD_0LA0RC_0RE1LF_---0LF_1LG0LE_0RA1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_2010_24 : ~halts (TM_from_str "1RB1LB_1RC1LG_1RD---_0RE0RD_1RF1RD_1LG1RE_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RG_1LD---_0LE0LD_1LF1LD_1RG1LE_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E G A [0] [0] [0;1] [1;1] 5000%N. Qed.
