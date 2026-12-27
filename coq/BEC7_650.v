(* BEC7_650.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 650) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_650_00 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE0LD_1RC---_0LG0LF_1RA1LF_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_650_01 : ~halts (TM_from_str "1RB0RA_1LC0RC_0LE0LD_1LC1LF_1RA1LG_---0RE_1LE0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_650_02 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LG1LD_1RE1RB_---1LF_1LB0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_650_03 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RF1LD_0LE0LG_1LC0LE_1RA1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_650_04 : ~halts (TM_from_str "1RB0RA_1LC1LE_0LD1LC_1RE1LD_1LD1RF_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1101 *)
Lemma bec7_650_05 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RB0LD_0LE0LD_0LC0RG_1RG0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0LB0RD_0RE0RD_0RC0LG_1LG0LA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1;0;1] [1;1;0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_650_06 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE1LD_0LE0LG_1RA1LC_1LG1RB_---0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_650_07 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1LC_1RE0LE_1RA1LF_0LG0LB_1RF0LB") c0.
Proof. solve_bec7_vm 1000%N 3%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_650_08 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD1RG_1LE1LD_1LF0LE_1RA0RD_---0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_650_09 : ~halts (TM_from_str "1RB0RA_1RC0LG_0RD1LF_1LE---_0LF1LG_1RA1LF_0LA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_650_10 : ~halts (TM_from_str "1RB0RA_1RC0LG_1RD1LF_1LE---_1LG0LC_1RA1LF_0LA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_650_11 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD1LG_0RD0LE_0LF1LC_1LB0RD_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_650_12 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD0RA_1RB0LE_0LG1LF_1LD---_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_650_13 : ~halts (TM_from_str "1RB0RA_1RC1RA_1RD0LE_0LE0LC_1LF1LC_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_650_14 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LE1RD_0LE1LD_1RA0LF_1LG0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_650_15 : ~halts (TM_from_str "1RB0RB_1LC0RB_0RC1LD_0LE1LC_1RA0LF_1LG0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_650_16 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LD1RC_0RE0LD_1LC1RA_1RG1RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LF_1RD1LC_0LE0RD_1RC1LA_1LG1LB_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_650_17 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1LE1LF_0RB0LG_1RE0LD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1RE1RF_0LB0RG_1LE0RD_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_650_18 : ~halts (TM_from_str "1RB0RB_1LC1RB_---1RD_1RA0LE_1RC1RF_1LG0RF_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_---1LD_1LA0RE_1LC1LF_1RG0LF_0RG1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_650_19 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RF0RD_1LE1RD_0LC0LE_1RA0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_1LF0LD_1RE1LD_0RC0RE_1LA0LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_650_20 : ~halts (TM_from_str "1RB0RB_1RC---_1LD1RA_0RE1RD_1LF0RD_0LG0LA_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_1RD1LA_0LE1LD_1RF0LD_0RG0RA_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_650_21 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LD0RF_0LE1LD_1RA0LD_---1LG_0LF0LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_650_22 : ~halts (TM_from_str "1RB0RC_0LA0LE_1LD---_1RE0LD_0RF1RE_1LC0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1RD---_1LE0RD_0LF1LE_1RC0LG_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_650_23 : ~halts (TM_from_str "1RB0RC_0RC0RA_1RD0LC_0RE1RD_1LF1RG_1LC1LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LA_1LD0RC_0LE1LD_1RF1LG_1RC1RA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_650_24 : ~halts (TM_from_str "1RB0RC_1LC0LE_0RE0LD_1LC0LC_1LG1RF_1RA0RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_0LE0RD_1RC0RC_1RG1LF_1LA0LG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
