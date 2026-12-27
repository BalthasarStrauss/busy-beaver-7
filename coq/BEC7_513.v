(* BEC7_513.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 513) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_513_00 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RG_1LD1RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LG_1RD1LF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_513_01 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LD0RC_0LD0LE_1LA1LE_0RA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LF_1RD0LC_0RD0RE_1RA1RE_0LA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_513_02 : ~halts (TM_from_str "1RB1RC_1LC0LB_0RE1RD_1LB1RD_0RG1RF_0LA---_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RB_0LE1LD_1RB1LD_0LG1LF_0RA---_0RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=01 *)
Lemma bec7_513_03 : ~halts (TM_from_str "1RB1RC_1LC1RA_0RD0LC_1LE---_1LF0RG_1LG0LE_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LA_0LD0RC_1RE---_1RF0LG_1RG0RE_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C F [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_513_04 : ~halts (TM_from_str "1RB1RC_1LC1RG_0RG1LD_1RA0RE_1LF0RE_0LF1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_0LG1RD_1LA0LE_1RF0LE_0RF1RD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_513_05 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1LB_1LE0RE_1RF1RE_1LG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1RB_1RE0LE_1LF1LE_1RG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_513_06 : ~halts (TM_from_str "1RB1RD_0LC0RB_1RA1LD_1RC1LE_0RF1LG_---0LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_513_07 : ~halts (TM_from_str "1RB1RD_1LC---_0RA1LD_1RE0LB_1RF0RE_1LG1RE_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_0LA1RD_1LE0RB_1LF0LE_1RG1LE_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_513_08 : ~halts (TM_from_str "1RB1RD_1LC---_1RD0LB_1RG0LE_0LD1LF_1LE0LF_0RG0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat E G A [1] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=01 d1=01 *)
Lemma bec7_513_09 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RA0LB_1RE0LG_1RG0RF_0RB---_1LD0LD") c0.
Proof. solve_bec7_vm 1000%N 4%nat G F F [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_513_10 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RD0LB_1LA0RE_0RD1RC_1LC0LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_513_11 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA1RG_1LB1LE_1LF0LE_1RA0LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_1RA1LG_1RB1RE_1RF0RE_1LA0RC_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_513_12 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LG0LF_---1LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_513_13 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LF_1LB0LF_---1LG_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_513_14 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LG_0LF0LF_1RA1LD_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1010 *)
Lemma bec7_513_15 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LA0LD_1LE0RA_1LC0LF_1LG1LE_---1LD") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E B (@nil Sym) (@nil Sym) [1;0;1;1] [1;0;1;0] [1;1;1;0] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_513_16 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF0RG_1LC1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF0LG_1RC1LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_513_17 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1RG_1LC1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1LG_1RC1LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_513_18 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RE1LD_1RB0LD_1RA1RF_1LE0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LC_1LE1RD_1LB0RD_1LA1LF_1RE0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_513_19 : ~halts (TM_from_str "1RB1RE_0LC1LD_1RA0LB_1LC0RF_1LE1RC_1RD1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RD_1LA0RB_1RC0LF_1RE1LC_1LD1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_513_20 : ~halts (TM_from_str "1RB1RE_0RC0LB_1RD0LA_1LE0RG_1LF1LD_1LB1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RB_1LD0RA_1RE0LG_1RF1RD_1RB1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_513_21 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD0RG_0RA1LF_1LF1RE_0LD0LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LB_1RD0LG_0LA1RF_1RF1LE_0RD0RF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_513_22 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD---_1RA1RE_1LF0RE_0LF0LD_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD---_1LA1LE_1RF0LE_0RF0RD_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_513_23 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1RC_1LE0RC_1RG0LF_0LE1LD_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1LD1LC_1RE0LC_1LG0RF_0RE1RD_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_513_24 : ~halts (TM_from_str "1RB1RE_1LC0LB_1LD0LB_1RA---_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.
