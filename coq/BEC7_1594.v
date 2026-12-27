(* BEC7_1594.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1594) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1594_00 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0RC_1RE0LE_1LF1RB_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_1LD0LC_1LE0RE_1RF1LB_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1594_01 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RE_1RG1LE_1LF1LB_0LG---_1LA0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1594_02 : ~halts (TM_from_str "1RB1RA_0LC---_1RD1LC_1RE0RD_0LF1RB_0LG1LE_0RA0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1010 *)
Lemma bec7_1594_03 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD1LF_1RE---_1LF0RE_1LG1LC_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD1RF_1LE---_1RF0LE_1RG1RC_1LA0RF")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1594_04 : ~halts (TM_from_str "1RB1RA_0RC1LB_1RD0RA_1LE---_1LF1RE_0LG0LF_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RB_1LD0LA_1RE---_1RF1LE_0RG0RF_0LA0RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1594_05 : ~halts (TM_from_str "1RB1RA_0RC1LC_1RD0RA_1RE---_1LF1RE_0LG0LF_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RC_1LD0LA_1LE---_1RF1LE_0RG0RF_0LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1594_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_1RE0LF_0RG1LF_0LB0LD_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_---1RD_1LE0RF_0LG1RF_0RB0RD_0LE1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1594_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LE0LD_0LC1LB_0RF1RG_1RA0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RE0RD_0RC1RB_0LF1LG_1LA0LE_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1594_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_0RG1RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1LF_0LG1LA_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1594_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF0RG_1LD0RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF0LG_1RD0LB_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1594_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF1LD_1RG0RB_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF1RD_1LG0LB_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1594_11 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_0RE0LE_1LF0LG_1RF0RA_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_0LE0RE_1RF0RG_1LF0LA_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1594_12 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_0LD1RF_1LA1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_0RD1LF_1RA1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1594_13 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LF0RF_0RG1RA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RF0LF_0LG1LA_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1594_14 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RG1RF_1LA0RC_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LG1LF_1RA0LC_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1594_15 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RG1RF_1LA1RB_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LG1LF_1RA1LB_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1594_16 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LG_0RA0RF_1LE0RC_1LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RG_0LA0LF_1RE0LC_1RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1594_17 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0RF0RE_0RG0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0LF0LE_0LG0RB_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1594_18 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LE1LD_1RB0LD_0RB1RF_1LA1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_1RE1RD_1LB0RD_0LB1LF_1RA1LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1594_19 : ~halts (TM_from_str "1RB1RA_1LC0RF_---1LD_1LE0LD_0RA1LG_0RG0RF_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_---1RD_1RE0RD_0LA1RG_0LG0LF_0RE1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=11 *)
Lemma bec7_1594_20 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RA1LD_1LE0LG_0RF0LD_1LE0RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_1LA1RD_1RE0RG_0LF0RD_1RE0LB_---0RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat A D G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1594_21 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LC0LD_1RE1LD_0RF0RA_1LF1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LG_0RC0RD_1LE1RD_0LF0LA_1RF1LD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1594_22 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RA1LD_0LC0LD_0RB1RF_0RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LE_0LA1RD_0RC0RD_0LB1LF_0LG---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1594_23 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RA1LD_0LC0LD_1LA1RF_0RG---_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LE_0LA1RD_0RC0RD_1RA1LF_0LG---_0LE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1594_24 : ~halts (TM_from_str "1RB1RA_1LC1RF_0RA1LD_0RE0LD_0LB1RB_1RG0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LF_0LA1RD_0LE0RD_0RB1LB_1LG0LB_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
