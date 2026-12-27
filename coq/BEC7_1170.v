(* BEC7_1170.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1170) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1170_00 : ~halts (TM_from_str "1RB---_1LC1RC_0RA0LD_0RE1LD_1RF0LG_1RG0RE_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LC_0LA0RD_0LE1RD_1LF0RG_1LG0LE_0RD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D [1] [1] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1170_01 : ~halts (TM_from_str "1RB---_1LC1RD_1RD1LC_0RE0RD_0LF1LG_1LE0LG_1LA0LC") c0.
Proof. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1170_02 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1RC_0RE0LD_0LF1RF_0RG0RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD1LC_0LE0RD_0RF1LF_0LG0LA_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1170_03 : ~halts (TM_from_str "1RB---_1RC---_0RD0RC_1RE1RD_1LF1RC_0RA1LG_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC---_0LD0LC_1LE1LD_1RF1LC_0LA1RG_0RF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1170_04 : ~halts (TM_from_str "1RB---_1RC0LD_0LD1RF_1LA1LE_1LG1LB_1LB0RF_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1170_05 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_0RC1RE_1LF1RE_0LD0LF_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_0LC1LE_1RF1LE_0RD0RF_0LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1170_06 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0RG_1LE1RD_0RF0LE_0LD1RG_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1LD0LG_1RE1LD_0LF0RE_0RD1LG_0LB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1170_07 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RF_1LE1RD_0RF0LE_0LD1RG_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LF_1RE1LD_0LF0RE_0RD1LG_1RF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1170_08 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0LC_1RE1LD_1RA0RF_0RG1RF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0RD0RC_1LE1RD_1LA0LF_0LG1LF_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1170_09 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_0RF0LE_1LD0LD_1RC1RA_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_0LF0RE_1RD0RD_1LC1LA_0RD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1170_10 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RB_1LE0LD_1LF0LB_1LA1LC_0RC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LB_1RE0RD_1RF0RB_1RA1RC_0LC0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1170_11 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF1LF_1LB0LG_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1170_12 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RC_0RE0LD_0LC1RF_0RG0RA_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD1LC_0LE0RD_0RC1LF_0LG0LA_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1170_13 : ~halts (TM_from_str "1RB---_1RC1LF_0LD0RG_0RB0LE_1LF1LA_1LB0LC_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=10 d1=01 *)
Lemma bec7_1170_14 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LA_0LE0RC_1LE1RB_0LB1LG_0LB0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1170_15 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RC_0LD0LE_1RF1RC_0RG0LB_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_1RD0LC_0RD0RE_1LF1LC_0LG0RB_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1170_16 : ~halts (TM_from_str "1RB---_1RC1RD_0LB1RG_0LE0RC_1LF1LE_1RC0LD_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1170_17 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RC0LE_0LG1LC_1RC1RA_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LC0RE_0RG1RC_1LC1LA_1LB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1170_18 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0RF0LE_0LD1LC_0RA0LG_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0LF0RE_0RD1RC_0LA0RG_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1170_19 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RG0RD_1LE1RF_1LA1RE_1RC0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_1LG0LD_1RE1LF_1RA1LE_1LC0LF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1170_20 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RG1LD_1LA0RB_1RG1RF_0RD---_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1LG1RD_1RA0LB_1LG1LF_0LD---_1LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1170_21 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RD1LC_1RE0RB_0RF---_1RG0LD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1LD1RC_1LE0LB_0LF---_1LG0RD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1170_22 : ~halts (TM_from_str "1RB0LA_0LC0RG_1LD1LB_1RE1LA_1RF0RD_1RB---_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LG_1RD1RB_1LE1RA_1LF0LD_1LB---_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1170_23 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LA1RG_---0RF_1RC0RG_1RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LE_1RA1LG_---0LF_1LC0LG_1LD0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1170_24 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LD1RE_1LA0LE_1RF0LC_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LD_1RD1LE_1RA0RE_1LF0RC_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.
