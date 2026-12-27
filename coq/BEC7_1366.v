(* BEC7_1366.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1366) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1366_00 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RC_1RE0LA_1LF1RB_1LG1RF_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1LD0LC_1LE0RA_1RF1LB_1RG1LF_1RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1366_01 : ~halts (TM_from_str "1RB1LD_0RC0LB_1RD1RA_1LE0RG_0RC1LF_0LE---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RB_1LD1LA_1RE0LG_0LC1RF_0RE---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1366_02 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_0LF0RE_1RG---_0LC---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1366_03 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RC_1LA0LG_0RF0RE_1LF0LD_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1366_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD0RE_1LA1LE_1LG1LF_0RF0LA_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1366_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0RD_1LF---_0LG1LA_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1366_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LA0LE_1RF0LG_0LG1LA_---1LE") c0.
Proof. solve_bec7_vm 1000%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1366_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1RB0LF_1LD1LE_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1366_08 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_1LG0LE_1RF0LB_1RC1LF_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1366_09 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_0LE0RA_1LB1RE_1LB0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1366_10 : ~halts (TM_from_str "1RB1LD_1RC1RA_0LA0RE_1LB0LD_0RF---_0LB0RG_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LA_0RA0LE_1RB0RD_0LF---_0RB0LG_1LF1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1366_11 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LD0RB_1RG0LE_0LD1LF_1LC1LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RD0LB_1LG0RE_0RD1RF_1RC1RF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1366_12 : ~halts (TM_from_str "1RB1LD_1RC1RF_0RD1RE_1LB1RD_0LA---_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LF_0LD1LE_1RB1LD_0RA---_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1366_13 : ~halts (TM_from_str "1RB1LE_0LC---_1RD1LC_1RA0RE_0RF1RE_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_1LD1RC_1LA0LE_0LF1LE_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1366_14 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RC_0LD1LE_0RF1LA_---1RG_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LC_0RD1RE_0LF1RA_---1LG_1LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1366_15 : ~halts (TM_from_str "1RB1LE_1LC---_1LF0LD_0RE1LC_0LB0RD_1RG0LF_0LA1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1366_16 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RA0LD_0LC1LB_0RF1RE_---0RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LA0RD_0RC1RB_0LF1LE_---0LG_0RC1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1366_17 : ~halts (TM_from_str "1RB1LE_1LC1LF_1LD1RC_0RB0LE_---1LA_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1366_18 : ~halts (TM_from_str "1RB1LE_1LC1LF_1RD0RC_1LA0LE_0LD0RG_1RC1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1366_19 : ~halts (TM_from_str "1RB1LE_1LC1RG_1LD1RC_1LE0LD_1RF1LA_0RA0RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_1RD1LC_1RE0RD_1LF1RA_0LA0LA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1366_20 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD0RC_0LA1LF_0LG0LB_1RC1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1366_21 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LA1RC_1LG1RB_1LB0LF_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1366_22 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD0RC_0LA1RD_1LF1RC_---1RB_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1366_23 : ~halts (TM_from_str "1RB1LF_0LC1RE_1RD1LC_1LA0RD_0LA0RB_1LG0LC_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1366_24 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD---_1RE1RD_1LA0RA_0RE0LF_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD---_1LE1LD_1RA0LA_0LE0RF_0LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
