(* BEC7_666.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 666) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_666_00 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LB1LD_0LE0RB_1RC1LG_1RA1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_666_01 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB---_1RA1LE_1RG0RE_0LG0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_666_02 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF0LD_0LE---_0RB1LE_1LE1RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_666_03 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LF1LD_0LE---_1RA1LE_0LG---_1LG0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_666_04 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE1LD_0LB0RC_1RF---_0LD1LG_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_666_05 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LG1LD_1RE0LF_---1LD_1LC0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_666_06 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RE0LD_1LB0LG_1RA1LE_0RD1RA_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_666_07 : ~halts (TM_from_str "1RB0RA_1LC1LG_1RF0LD_1LE1LB_1LC0LE_1RA1LF_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_666_08 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LF0LD_0RE1LG_0LC0RA_1RE1LC_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_666_09 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD1LC_1LE1LG_1RA1LE_1RB0LD_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_666_10 : ~halts (TM_from_str "1RB0RA_1RC1RA_1RD---_1RE1RD_1LF0RA_0RD1LG_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_1LD---_1LE1LD_1RF0LA_0LD1RG_1RF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_666_11 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD0LE_1LG0LE_---1LF_0LC0LD_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_666_12 : ~halts (TM_from_str "1RB0RB_0LC0LF_0LD1LB_0LE1RB_1RF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_666_13 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LG0LD_0LE---_1RF0LG_0LG1RA_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_666_14 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LD1RC_0RE0LD_1LC1RA_1RG1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LF_1RD1LC_0LE0RD_1RC1LA_1LG1LB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_666_15 : ~halts (TM_from_str "1RB0RB_1LC0RG_0RG1RD_1LE1RD_1LF0LE_0LC---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_0LG1LD_1RE1LD_1RF0RE_0RC---_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=11 *)
Lemma bec7_666_16 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD1LD_1RE0LC_1RF0RA_0LB1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD1RD_1LE0RC_1LF0LA_0RB1LG_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D C [1] [0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_666_17 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RB_---1LE_0LE0LF_0LG0LF_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD1LB_---1RE_0RE0RF_0RG0RF_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E G [1;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_666_18 : ~halts (TM_from_str "1RB0RC_0LA0RB_1LD1LF_0LE1LD_1RA1LC_0RE0LG_---0LC") c0.
Proof. solve_bec7_vm 1000%N 4%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_666_19 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD1RC_1LA0LD_0RF1LG_---1RG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD1LC_1RA0RD_0LF1RG_---1LG_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_666_20 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF1LE_---1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF1RE_---1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_666_21 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE1RD_1LB1RF_1RG0LE_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE1LD_1RB1LF_1LG0RE_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_666_22 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RA_0RE0LD_1LF1LG_1RG0RG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1RD1LA_0LE0RD_1RF1RG_1LG0LG_0RA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_666_23 : ~halts (TM_from_str "1RB0RC_1RC---_1RD0RD_1LE1RD_0LF0LE_1RG1LF_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1LD0LD_1RE1LD_0RF0RE_1LG1RF_1LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_666_24 : ~halts (TM_from_str "1RB0RC_1RC0RD_0LD0RA_0LF1LE_1LF1LC_1LB1RG_---0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A C [0;0] [1;1] [0;1] [1;1] 5000%N. Qed.
