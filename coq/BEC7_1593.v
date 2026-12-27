(* BEC7_1593.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1593) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1593_00 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LC0LD_1LA1LE_0RE0RC_1LA0LG_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1593_01 : ~halts (TM_from_str "1RB1LF_0RC0RD_1RD1RB_1RE---_0RF1RG_1LG0RE_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LD_1LD1LB_1LE---_0LF1LG_1RG0LE_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G A [1] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1593_02 : ~halts (TM_from_str "1RB1LF_0RC1LD_1RD---_1RE0RA_1LA1RD_0RE0LG_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RD_1LD---_1LE0LA_1RA1LD_0LE0RG_0RF0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1593_03 : ~halts (TM_from_str "1RB1LF_0RC1LF_1RD0RB_1RE1RB_1LA---_0LA0LG_0LA0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1593_04 : ~halts (TM_from_str "1RB1LF_1LC0LD_1RG0RD_0RF1RE_0LA0RE_0LB---_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1593_05 : ~halts (TM_from_str "1RB1LF_1LC0LD_1RG0RD_1LC1RE_0LA0RE_0LB---_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1593_06 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LD_1RA0LE_0RC0RG_1LA0LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1593_07 : ~halts (TM_from_str "1RB1LF_1LC0RF_0LC0LD_1RE1RB_1RD1RG_0RB1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LF_0RC0RD_1LE1LB_1LD1LG_0LB1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1593_08 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RE0LD_1LB0LC_---0RA_0RG0RE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_1LE0RD_1RB0RC_---0LA_0LG0LE_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1593_09 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RE0LD_1LB0LD_---0RA_0RG0RE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_1LE0RD_1RB0RD_---0LA_0LG0LE_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1593_10 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD0RF_0LF0LE_1LG1LC_1LA0RC_---0LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1593_11 : ~halts (TM_from_str "1RB1LF_1RC1RF_1LD1RC_1LE0LD_0RA0RG_0RB0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LF_1RD1LC_1RE0RD_0LA0LG_0LB0LE_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1593_12 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD1RB_0LE---_1LF0RG_1LA0LF_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_0LD1LB_0RE---_1RF0LG_1RA0RF_0LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1593_13 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD1RC_1LE0RC_1RA0LF_0LE1LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD1LC_1RE0LC_1LA0RF_0RE1RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1593_14 : ~halts (TM_from_str "1RB1LG_0LC---_1RD0LD_1LE0RD_0LF1LE_1RC1LA_1RE0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1593_15 : ~halts (TM_from_str "1RB1LG_0RC0LB_0RD0RB_1LE0LG_1LF1LG_1LD---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1593_16 : ~halts (TM_from_str "1RB1LG_0RC0RD_0RD0RB_1LE0LG_1LF1RA_1LD---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1593_17 : ~halts (TM_from_str "1RB1LG_1LB0LC_1RD1LF_1RE1LD_0LC0RE_---0LG_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1593_18 : ~halts (TM_from_str "1RB1LG_1LB1RC_1RD1LC_1RE0RD_0LE1LF_0LG1LC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_1593_19 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RE0LD_0LC---_1LB0RF_1RA1RG_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LE0RD_0RC---_1RB0LF_1LA1LG_0LB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1593_20 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LG1LD_1RE1LD_1RF0RE_0LB1RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1593_21 : ~halts (TM_from_str "1RB1LG_1LC1LB_0LD1LB_1RE0LD_0RE0RF_1LA1RF_---0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1593_22 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_1RE---_1LA1RF_1RD0RA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_1LE---_1RA1LF_1LD0LA_0RC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_1593_23 : ~halts (TM_from_str "1RB1LG_1LC1RF_0RD1LB_---0LE_1LA0LE_0RF1RG_1LD0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1593_24 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0LB_1RE0LD_0RE0RF_1LF0LG_0RC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
