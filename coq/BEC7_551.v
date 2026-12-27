(* BEC7_551.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 551) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_551_00 : ~halts (TM_from_str "1RB1RA_1LC1RA_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LA_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=10 *)
Lemma bec7_551_01 : ~halts (TM_from_str "1RB1RA_1LC1RG_0LG0LD_0LE0LF_1RE0RA_---0LE_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LG_0RG0RD_0RE0RF_1LE0LA_---0RE_0LB0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C G [0] [0] [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_551_02 : ~halts (TM_from_str "1RB1RA_1RC1RA_1RD0RG_1LE0RC_1RA0LF_0LE1LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LA_1LD0LG_1RE0LC_1LA0RF_0RE1RD_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_551_03 : ~halts (TM_from_str "1RB1RA_1RC1RA_1RD1RC_1LE0RC_0RG0LF_0LE1LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LA_1LD1LC_1RE0LC_0LG0RF_0RE1RD_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_551_04 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD0RB_1RF0LE_0LG1LC_1RC1LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LF_1RD0LB_1LF0RE_0RG1RC_1LC1RA_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_551_05 : ~halts (TM_from_str "1RB1RB_0LC0LD_1LE1LD_1LB0RG_1RF1LE_0RA0RF_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_551_06 : ~halts (TM_from_str "1RB1RB_0RC---_1RD0RA_1RE0LF_1LF0RD_0RC0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC---_1LD0LA_1LE0RF_1RF0LD_0LC0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_551_07 : ~halts (TM_from_str "1RB1RC_0LC0RF_0RD0LB_1LE1RA_1LC0RG_1RG---_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LF_0LD0RB_1RE1LA_1RC0LG_1LG---_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_551_08 : ~halts (TM_from_str "1RB1RC_0RC1LE_1LD0RC_0LD1LA_0RG1RF_1LD1RE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1RE_1RD0LC_0RD1RA_0LG1LF_1RD1LE_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_551_09 : ~halts (TM_from_str "1RB1RC_1LA---_1RF0LD_0LC1LE_1LC0RG_1LE1RA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA---_1LF0RD_0RC1RE_1RC0LG_1RE1LA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_551_10 : ~halts (TM_from_str "1RB1RD_0LC0RB_1RA1LD_0LE1LD_0RB0LF_1LB1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_551_11 : ~halts (TM_from_str "1RB1RD_1LC---_1RD1LC_0LE0RD_1LF1LG_0RG0LG_0LA0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_551_12 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LE1LD_1LC0LB_1RF0LE_0RF1RD_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_551_13 : ~halts (TM_from_str "1RB1RD_1LC1RA_0RD0LC_1LE0RB_1LF---_1LG1LC_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LA_0LD0RC_1RE0LB_1RF---_1RG1RC_0RB0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_551_14 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RA1LC_---0RE_1LF0LE_1RG1LE_1RA0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat E G G [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_551_15 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RB0LD_0RE0LC_1RA0RF_---1RC_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LG_1LB0RD_0LE0RC_1LA0LF_---1LC_1LB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_551_16 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0RC_0LE1RA_0LF1LF_1LD1RG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_551_17 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LF_1RB0LF_---1LG_1LD0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_551_18 : ~halts (TM_from_str "1RB1RE_0LC0RB_0RD1LD_0LE1LD_1RA0LF_---1LG_1LE0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_551_19 : ~halts (TM_from_str "1RB1RE_0LC0RB_0RD1LD_0LE1LD_1RA0LF_---1LG_1LE0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_551_20 : ~halts (TM_from_str "1RB1RE_0LC0RE_1LD1LC_1RA---_1LB0LF_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_551_21 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RC_0LE0LD_0RA0LF_0LG---_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LE_1RD1LC_0RE0RD_0LA0RF_0RG---_1RE0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_551_22 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_0LA1RG_1LF0RE_0LF0LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_0RA1LG_1RF0LE_0RF0RA_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_551_23 : ~halts (TM_from_str "1RB1RE_1LC---_1LD0LC_1RA0RG_0RF0LD_1LD0RD_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1RD0RC_1LA0LG_0LF0RD_1RD0LD_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_551_24 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LD1RC_1LE0LD_0RA1LG_1RA0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RF_1RD1LC_1RE0RD_0LA1RG_1LA0LF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.
