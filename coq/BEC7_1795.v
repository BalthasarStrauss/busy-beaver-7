(* BEC7_1795.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1795) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1795_00 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RC0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LC0LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1795_01 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RG0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LG0LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1795_02 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF1RG_---0RC_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF1LG_---0LC_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1795_03 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_1RG1RF_1RA0RC_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_1LG1LF_1LA0LC_1RB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1795_04 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0RG1RF_0LB---_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0LG1LF_0RB---_1RB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1795_05 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LE1LD_1RB0LD_0RB1RF_1LA0RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_1RE1RD_1LB0RD_0LB1LF_1RA0LG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1795_06 : ~halts (TM_from_str "1RB1RA_1LC1LB_1LD0LD_1RE1LC_0RF0RE_---1RG_1RA1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1795_07 : ~halts (TM_from_str "1RB1RA_1LC1LE_---1LD_1LA0LD_0RF0RB_0RB1RG_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_---1RD_1RA0RD_0LF0LB_0LB1LG_1LE1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1795_08 : ~halts (TM_from_str "1RB1RA_1LC1LF_---1LD_1LE0LD_0RB1RG_0RE0RA_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RF_---1RD_1RE0RD_0LB1LG_0LE0LA_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1795_09 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LD1LD_1RE0LC_0RE1RA_0LG1LB_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1795_10 : ~halts (TM_from_str "1RB1RA_1LC1RA_1RD1RC_1LE0RC_1RA0LF_0LG1LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LA_1LD1LC_1RE0LC_1LA0RF_0RG1RD_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1795_11 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RA1LD_0LC0LD_0RG1RF_0RG---_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LE_0LA1RD_0RC0RD_0LG1LF_0LG---_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1795_12 : ~halts (TM_from_str "1RB1RA_1RC0RA_0LD1RG_1LF1RE_1RD---_1RD0LG_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LA_0RD1LG_1RF1LE_1LD---_1LD0RG_0LB0RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E G F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1795_13 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD0LC_0RA1LC_1RG0RF_1RG---_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD0RC_0LA1RC_1LG0LF_1LG---_1RC1LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1795_14 : ~halts (TM_from_str "1RB1RA_1RC1RA_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LA_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1795_15 : ~halts (TM_from_str "1RB1RB_0LC0RE_1LD1LC_1RA1LF_1RB0RB_1LA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1795_16 : ~halts (TM_from_str "1RB1RB_0RC1RD_1LD---_0RE1RA_1LF0RD_0LF0LG_1RG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LD_1RD---_0LE1LA_1RF0LD_0RF0RG_1LG1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1795_17 : ~halts (TM_from_str "1RB1RB_1LC0RB_0RD0RC_1LE1RC_0LF---_1LG0LE_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LB_0LD0LC_1RE1LC_0RF---_1RG0RE_1RA1RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1795_18 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RB_1RF0LE_0LD1LC_---1LA_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LG_1RD0LB_1LF0RE_0RD1RC_---1RA_1LC1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1795_19 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD0RC_0LD1LA_0RF1RB_0RG1RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LE_1RD0LC_0RD1RA_0LF1LB_0LG1LB_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1795_20 : ~halts (TM_from_str "1RB1RC_0LA1RF_0LD0LG_1LE1LC_1RF1LE_0RB0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1795_21 : ~halts (TM_from_str "1RB1RC_0LA1RG_1LD0LE_1RF1LE_0LC---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1795_22 : ~halts (TM_from_str "1RB1RC_0LB1LC_0RD0LA_0RG1RE_1RF---_0RC1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RB1RC_0LD0RA_0LG1LE_1LF---_0LC1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1795_23 : ~halts (TM_from_str "1RB1RC_0LC---_1LD1RC_1RG0RE_1LF1RE_0LD0LF_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RD1LC_1LG0LE_1RF1LE_0RD0RF_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1795_24 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1LF_---1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1RF_---1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
