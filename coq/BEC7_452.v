(* BEC7_452.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 452) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=001 *)
Lemma bec7_452_00 : ~halts (TM_from_str "1RB0LB_0LC1LE_1LD1RC_1RE1LB_---1RF_1RC0RG_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1RD1LC_1LE1RB_---1LF_1LC0LG_0LA1LB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat G C (@nil Sym) (@nil Sym) [0;1;1] [0;0;1] [0;1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_452_01 : ~halts (TM_from_str "1RB0LB_0RC---_1RD1LG_0LE0RD_0LA0LF_1RC1RG_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_452_02 : ~halts (TM_from_str "1RB0LB_0RC1LF_1RD0RE_0LE0RD_0LA1LA_---1LG_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_452_03 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1LD_0RA1RG_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_452_04 : ~halts (TM_from_str "1RB0LB_1LC0LG_1RE0LD_1RE1LA_1RF1LE_0LD0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_452_05 : ~halts (TM_from_str "1RB0LB_1LC0RG_0RE0LD_0LC0LF_1LF---_1RF1RA_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0LE0RD_0RC0RF_1RF---_1LF1LA_1LB0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_452_06 : ~halts (TM_from_str "1RB0LB_1RC1LB_0RD0RC_1LE1RD_1RD0LF_1LG1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_452_07 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD0RC_0RF0LE_1RF1LE_---1RG_1LA0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_452_08 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_0RC1LE_1RC0LE_0RG1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LF_0LC1RE_1LC0RE_0LG1LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_452_09 : ~halts (TM_from_str "1RB0LC_0LC1LE_---0LD_1LE0RD_0LF1LE_1RG1LG_1RD1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_452_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LG_1LE---_1RF1LE_0LC0RF_1RD1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_452_11 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD1LC_0RD0RB_0LG0RF_---1LB_1RD0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_452_12 : ~halts (TM_from_str "1RB0LC_1LA1RA_0RD0LA_1RE0RF_1RB1RC_1LA1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LA_0LD0RA_1LE0LF_1LB1LC_1RA1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_452_13 : ~halts (TM_from_str "1RB0LC_1LC---_1LE0LD_0LB0RD_1RF1LA_1RG1LF_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=10 *)
Lemma bec7_452_14 : ~halts (TM_from_str "1RB0LC_1LC1LG_0RD0LB_1LF1RE_1RD0RE_---0LA_1LB0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_452_15 : ~halts (TM_from_str "1RB0LC_1RC0LE_1RD1LG_1LE0RD_0LF1LE_1RC1LA_---1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_452_16 : ~halts (TM_from_str "1RB0LC_1RC0RC_0LD1RE_0RA1LD_0RF0RE_1RG---_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LC_0RD1LE_0LA1RD_0LF0LE_1LG---_0LA1LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B D D [1] [1] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_452_17 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LC1LD_1RB1RE_1LC0RF_0RE---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_0RC1RD_1LB1LE_1RC0LF_0LE---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_452_18 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1LE1RD_0LF0LE_1RG1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0LA_1RE1LD_0RF0RE_1LG1LD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=4 qL=- d1=0011 *)
Lemma bec7_452_19 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD1RE_0LE0LD_0RA0LC_0RG0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD1LE_0RE0RD_0LA0RC_0LG0LD_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 4%nat A C (@nil Sym) (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_452_20 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA1LB_1LG1LE_1RF0LE_0RF0RB_---1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_452_21 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LD1LC_1LE1LA_1LF---_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_452_22 : ~halts (TM_from_str "1RB0LD_1RC0LB_0LD0RC_0RA1LE_1LF1LA_1RG---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_452_23 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RD_0RC1LE_1LA0LF_1LB1LG_0RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_452_24 : ~halts (TM_from_str "1RB0LD_1RC1LB_0RD0RC_1LE1LB_1RF1RA_0LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
