(* BEC7_170.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 170) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1100 *)
Lemma bec7_170_00 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD1RC_0RG1LE_---1LF_0LC0RG_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD1LC_0LG1RE_---1RF_0RC0LG_0LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B E (@nil Sym) (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_170_01 : ~halts (TM_from_str "1RB0LG_0LC0LE_1LD1LB_1LA0LB_1RF1LE_0RA0RF_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_170_02 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LG0LD_1LE1LB_0RF---_0RB1RA_1LA0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_170_03 : ~halts (TM_from_str "1RB0LG_0LC0RG_0RE1RD_1RC0LD_1LF1RA_1RA---_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LG_0LE1LD_1LC0RD_1RF1LA_1LA---_0LF1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_170_04 : ~halts (TM_from_str "1RB0LG_0RC0RE_1RD1LC_0LB0RD_0LF1RC_1LE0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_170_05 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LC0LD_0LE0RF_1RD1RE_1LA1RF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_0RC0RD_0RE0LF_1LD1LE_1RA1LF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_170_06 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD1LC_0RE1RG_0RB1RF_---1RB_1LA0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_170_07 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LF0LD_1RE1LD_1RB1LA_0RB0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_170_08 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA1LD_1LE1LB_1RF---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_170_09 : ~halts (TM_from_str "1RB0LG_1LC1LD_1LF1LD_1RE0LD_0RE0RB_---1LA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_170_10 : ~halts (TM_from_str "1RB0LG_1LC1RB_1RD0LC_0RD1RE_0LE1LF_0LA0RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_170_11 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RA_1RE0LD_0LF0RD_---1LA_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LA_1LE0RD_0RF0LD_---1RA_1RD1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_170_12 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF0LD_1LB0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_170_13 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RB1LE_1LB0LF_1RC0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_170_14 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE0RG_1LF---_0LA0LD_0LC1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=10 d1=1 *)
Lemma bec7_170_15 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_1RE1LG_0LE1LF_1LE0LA_1LB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C D [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_170_16 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE1LF_0RA1LC_---0LA_1LD1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_170_17 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE1RD_0RE1LF_0LA0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_170_18 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_1LE0LF_1LA1LF_0LD0RB_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=111 *)
Lemma bec7_170_19 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD1RE_---0LC_0RB0RC_1LG0LA_1LB1LF") c0.
Proof. solve_becpos7_vm 1000%N 0%nat G E (@nil Sym) (@nil Sym) [1;1;0] [1;1;1] [0;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_170_20 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RB_1RE0LF_1RA1LE_1LG1LD_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_170_21 : ~halts (TM_from_str "1RB0RA_0LC0LB_0LE0RD_1RC---_1RF1LE_1LG1LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_170_22 : ~halts (TM_from_str "1RB0RA_0LC0LD_1RE1LD_0LB1LG_1LF0RF_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_170_23 : ~halts (TM_from_str "1RB0RA_0LC0LG_1RA0LD_0RE0LF_1RC1LG_0LE1LF_---0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_170_24 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1LE0RB_1LF0RC_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.
