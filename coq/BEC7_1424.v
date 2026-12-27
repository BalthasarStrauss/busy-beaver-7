(* BEC7_1424.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1424) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1424_00 : ~halts (TM_from_str "1RB0LA_0LB1LC_1RD0RG_1LF1RE_0RC---_1LA1RF_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1RC_1LD0LG_1RF1LE_0LC---_1RA1LF_0LC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1424_01 : ~halts (TM_from_str "1RB0LA_0LC---_0RD1LD_1RE0RG_1RF1RC_1LA1RF_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_0LD1RD_1LE0LG_1LF1LC_1RA1LF_0LD0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1424_02 : ~halts (TM_from_str "1RB0LA_0LC---_0RD1RC_1LE1RF_1LA0RF_1RC1RG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_0LD1LC_1RE1LF_1RA0LF_1LC1LG_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_1424_03 : ~halts (TM_from_str "1RB0LA_0LC0RD_0LE1LA_0RB0RF_1LF0LG_1RD0LD_1RA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1424_04 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RG1LA_0RE1RC_1RF0RG_1LC---_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_1LG1RA_0LE1LC_1LF0LG_1RC---_1LE0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1424_05 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0LF_1RE0RD_1LA1RD_1LG0LF_0LB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G D E [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_1424_06 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LA1RF_1LE0LD_1RF1LD_1RG0RF_1RC---") c0.
Proof. solve_bec7_vm 1000%N 4%nat D F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1424_07 : ~halts (TM_from_str "1RB0LA_0RC1LG_1LD0RE_1LA1RD_---0RF_1LC1RE_1LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RG_1RD0LE_1RA1LD_---0LF_1RC1LE_1RB1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1424_08 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1LE_1LA1RF_0RD---_1RG0LC_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1RE_1RA1LF_0LD---_1LG0RC_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1424_09 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1LF0RG_---1RB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_1RF0LG_---1LB_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1424_10 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RE_1RF0LC_1RG0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LE_1LF0RC_1LG0LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1424_11 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA0LC_1RB1RF_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA0RC_1LB1LF_1RB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1424_12 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RF_0LF0RE_1RG0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LF_0RF0LE_1LG0RD_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1424_13 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RC_1LA0RD_1RB0RF_1RG---_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD1LC_1RA0LD_1LB0LF_1LG---_1RD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_1424_14 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD0RE_1LA---_1LF0RF_1RB1LG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD0LE_1RA---_1RF0LF_1LB1RG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1424_15 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LA1RE_0LB0RG_1LB1RB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LD_1RA1LE_0RB0LG_1RB1LB_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=10 *)
Lemma bec7_1424_16 : ~halts (TM_from_str "1RB0LA_0RC1RG_0RD1RE_1LE0LA_0LF---_1LA0RF_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_0LD1LE_1RE0RA_0RF---_1RA0LF_0LE0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1424_17 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RE_1RB1RF_1RB0RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LE_1LB1LF_1LB0LD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1424_18 : ~halts (TM_from_str "1RB0LA_1LC0LB_0RE1RD_1LB1RD_0RF1RC_1RG1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RB_0LE1LD_1RB1LD_0LF1LC_1LG1LE_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1424_19 : ~halts (TM_from_str "1RB0LA_1LC0LB_1RD1LB_1RE0RD_1RF1RD_1RG1LA_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1424_20 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RE0LD_0LC0RA_1LC0RF_1RG---_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LE0RD_0RC0LA_1RC0LF_1LG---_1RA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1424_21 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RE0LD_0LC1LC_0RF0RA_1RG---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LE0RD_0RC1RC_0LF0LA_1LG---_1RA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1424_22 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1RF0RG_1RB1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1LF0LG_1LB1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1424_23 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1RF1RE_1RF0RB_1LG0RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_1LF1LE_1LF0LB_1RG0LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1424_24 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RE0LD_0RB1RG_---1RF_1RB0RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1LE0RD_0LB1LG_---1LF_1LB0LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
