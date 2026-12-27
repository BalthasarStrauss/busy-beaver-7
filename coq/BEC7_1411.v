(* BEC7_1411.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1411) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1411_00 : ~halts (TM_from_str "1RB0RA_1LC1RC_0LF1LD_0LE0LG_1LC0LD_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1411_01 : ~halts (TM_from_str "1RB0RA_1RC1LD_0LD1LE_1LB0LC_0LF1RA_0LG1RD_0LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_1411_02 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD---_1RE1LD_1LG1LF_1LE0LF_1LA0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_1411_03 : ~halts (TM_from_str "1RB0RB_0LC0RA_1LG1LD_1LE---_1RE1LF_1LC0LB_1RB0RE") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1411_04 : ~halts (TM_from_str "1RB0RB_1LC0LB_0RE1LD_1LB0RA_1RF1RC_1LG---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RB_0LE1RD_1RB0LA_1LF1LC_1RG---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1411_05 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LD1LC_1RA0LE_1RF0RE_0LF1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1411_06 : ~halts (TM_from_str "1RB0RB_1LC0RB_0RC1LD_0LE1LD_1RA0LF_1LG0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1411_07 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0LE1LC_0RF---_1RG0RA_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0RE1RC_0LF---_1LG0LA_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1411_08 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RB_0RC1LE_0LG0LF_1LD1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD1LB_0LC1RE_0RG0RF_1RD1LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1411_09 : ~halts (TM_from_str "1RB0RB_1RC1RB_1RD0RG_1LE0LD_---0LF_1RA1LF_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LB_1LD0LG_1RE0RD_---0RF_1LA1RF_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1411_10 : ~halts (TM_from_str "1RB0RC_1LA0RA_1RD0LC_0RE1RD_1LF1RG_1LC1LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LA_1LD0RC_0LE1LD_1RF1LG_1RC1RA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1411_11 : ~halts (TM_from_str "1RB0RC_1LC0LE_0RE0LD_1LC0LC_1LB1RF_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_0LE0RD_1RC0RC_1RB1LF_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1411_12 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RD1RC_1RE---_1LF1RE_0LG0LF_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LD1LC_1LE---_1RF1LE_0RG0RF_1LB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1411_13 : ~halts (TM_from_str "1RB0RC_1RC1LG_0LD0RA_0LE1LE_1LF1LC_1LG0LA_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1411_14 : ~halts (TM_from_str "1RB0RC_1RC1LG_0LD0RA_0LG0LE_---1LF_1LD0LD_1LB0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1411_15 : ~halts (TM_from_str "1RB0RC_1RC1LG_1LD0RA_1RF0LE_---1LC_1LB0LF_1LB1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1411_16 : ~halts (TM_from_str "1RB0RC_1RC1RA_1LD1RC_0RE0LD_1LF1RE_1RF1LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LA_1RD1LC_0LE0RD_1RF1LE_1LF1RG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1411_17 : ~halts (TM_from_str "1RB0RD_0LB1LC_1LD---_0RE1RG_1RF1RA_0LD0RE_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1RD---_0LE1LG_1LF1LA_0RD0LE_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1411_18 : ~halts (TM_from_str "1RB0RD_0LC1LF_1LD1LB_0LE0LB_1LF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1411_19 : ~halts (TM_from_str "1RB0RD_1RC---_0LA0RA_0RE1LG_1LF0RD_0LF0LG_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_0RA0LA_0LE1RG_1RF0LD_0RF0RG_1LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1411_20 : ~halts (TM_from_str "1RB0RD_1RC---_1LA0RE_1RE1RD_1LF0RE_0LF0LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_1RA0LE_1LE1LD_1RF0LE_0RF0RG_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0010 *)
Lemma bec7_1411_21 : ~halts (TM_from_str "1RB0RD_1RC0LF_0LD0LE_0RE1LD_1RF0LC_0RA1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RF_0RD0RE_0LE1RD_1LF0RC_0LA1LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;0;1;0] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1411_22 : ~halts (TM_from_str "1RB0RD_1RC0RB_0LD1LA_0LE1LD_1RF0LG_1RB1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1411_23 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LD---_1LF1RB_1RD0RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LE_1RD---_1RF1LB_1LD0LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1411_24 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_0LE1LD_1LF1LA_---0LG_1RD0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
