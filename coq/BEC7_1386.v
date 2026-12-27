(* BEC7_1386.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1386) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1386_00 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA0RD_1RG1LE_1LB1RF_1RE0RF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA0LD_1LG1RE_1RB1LF_1LE0LF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1386_01 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RB0LD_0RE0LC_1RA0RF_1LC1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LA_1LB0RD_0LE0RC_1LA0LF_1RC1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1386_02 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LC_0RA0RE_1RF0LB_0RG0RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RC_0LA0LE_1LF0RB_0LG0LD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1386_03 : ~halts (TM_from_str "1RB1RD_1LC1RC_---0RA_1LE0RC_0RG1LF_1LE0LF_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LC_---0LA_1RE0LC_0LG1RF_1RE0RF_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1386_04 : ~halts (TM_from_str "1RB1RD_1LC1RC_0RF1RD_1LE0RD_0LE1LA_---1RG_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LC_0LF1LD_1RE0LD_0RE1RA_---1LG_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1386_05 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LA1RC_1LE0RD_0LE1LA_0RC1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_0RA1LC_1RE0LD_0RE1RA_0LC1LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1386_06 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_0LE1LF_---1RF_1LG0LF_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1386_07 : ~halts (TM_from_str "1RB1RD_1RC1RG_0RD0RF_1LE0RB_0RA0LF_0LE0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LG_0LD0LF_1RE0LB_0LA0RF_0RE0RD_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1386_08 : ~halts (TM_from_str "1RB1RE_0RC0RF_0LD---_1LE0RF_1RF0LE_0LG0RA_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LF_0RD---_1RE0LF_1LF0RE_0RG0LA_1LA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1386_09 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD1RD_0RE---_1LF0RA_1LG1RF_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1LD1LD_0LE---_1RF0LA_1RG1LF_1RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1386_10 : ~halts (TM_from_str "1RB1RE_0RC1RB_0LD0RA_1RE1LF_1LD0RG_1RB0LF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_0RD0LA_1LE1RF_1RD0LG_1LB0RF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1386_11 : ~halts (TM_from_str "1RB1RE_1LC---_0LC1LD_1RA1RG_0RF0RF_0LD1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_0RC1RD_1LA1LG_0LF0LF_0RD1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0101 *)
Lemma bec7_1386_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LC_1LA0LB_1RF1RA_1LG---_0LD0LG") c0.
Proof. solve_becpos7_vm 1000%N 0%nat B A (@nil Sym) (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1386_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RA0LD_0LC1LB_1RB1RF_0RG---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1LA0RD_0RC1RB_1LB1LF_0LG---_0RC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1386_14 : ~halts (TM_from_str "1RB1RE_1LC1LA_1LD1RC_0RB0LD_---0RF_1LF1RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RA_1RD1LC_0LB0RD_---0LF_1RF1LG_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1386_15 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RD0LC_0RD0RE_1LF1RE_1LG0LB_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1386_16 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RD0LC_1LE1RG_1LF0RB_1LB1LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_0LD0RC_1RE1LG_1RF0LB_1RB1RG_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1386_17 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RB_0RE1RC_1LF0RE_0LF0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LB_0LE1LC_1RF0LE_0RF0RG_1RB0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1386_18 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RD_0RE1RA_0RF0LC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LD_0LE1LA_0LF0RC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1386_19 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RG_1LA1RG_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LG_1RA1LG_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1386_20 : ~halts (TM_from_str "1RB1RE_1RC0LA_0RD0RE_1LB1RD_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RA_0LD0LE_1RB1LD_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1386_21 : ~halts (TM_from_str "1RB1RE_1RC1LF_0RD0RF_0LD0LA_1LD0RE_1LA1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RF_0LD0LF_0RD0RA_1RD0LE_1RA1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1386_22 : ~halts (TM_from_str "1RB1RE_1RC1LF_1RD0RC_0LA1LF_1LA0LD_1LG1LD_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1386_23 : ~halts (TM_from_str "1RB1RF_0LC---_0LE1LD_1LE0RG_1RA0LC_1RE0LA_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_0RE1RD_1RE0LG_1LA0RC_1LE0RA_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1386_24 : ~halts (TM_from_str "1RB1RF_0LC0LD_0LD1LB_1LE1LG_1RF1LE_0RA0RF_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
