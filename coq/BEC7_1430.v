(* BEC7_1430.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1430) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1430_00 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RD1LC_1LF1LE_1LD0LE_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1430_01 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RG1LD_0LE0LB_0LF0LD_0RB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1430_02 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LE1LD_1LC---_1LF0LE_1LG1LF_1RB1LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat F A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1430_03 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_0LE0RC_1LC0LE_1RA1LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1430_04 : ~halts (TM_from_str "1RB0RA_1LC1RB_1RF1LD_0LE0LG_1LC---_1RA1LF_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1430_05 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD1LD_0LE0LF_1RC---_1RA0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1430_06 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE1LD_0LC0LG_0RF1LC_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1430_07 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RE1LD_0LB0LE_1RA0LF_0LE---_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1430_08 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RE0LD_1LB0LC_---0RF_1RB1RC_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_1LE0RD_1RB0RC_---0LF_1LB1LC_1LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1430_09 : ~halts (TM_from_str "1RB0RA_1RC---_0LD0LG_1LF1LE_---0LC_0RC0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1430_10 : ~halts (TM_from_str "1RB0RA_1RC---_0LD0RA_0LA0LE_0LF1LE_1RG1LF_1RA0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1430_11 : ~halts (TM_from_str "1RB0RA_1RC0LE_1LD---_1RF0RE_0LB1RD_1LG0RA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RE_1RD---_1LF0LE_0RB1LD_1RG0LA_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1430_12 : ~halts (TM_from_str "1RB0RA_1RC0RA_1RD1RE_1LE1RD_0RF0LE_0LD0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LA_1LD1LE_1RE1LD_0LF0RE_0RD0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1430_13 : ~halts (TM_from_str "1RB0RA_1RC0RG_1RD1LE_0LC0RA_1LC0LF_0RD0LD_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1430_14 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1LC_1RE0LE_1LF0LF_1RA1LE_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1430_15 : ~halts (TM_from_str "1RB0RB_0LC0RA_1LD1LC_1RE1LF_1LE1RB_0LD0LG_0LF---") c0.
Proof. solve_bec7_vm 1000%N 4%nat C B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1430_16 : ~halts (TM_from_str "1RB0RB_0LC0RE_1RA1LD_1LC0LF_1LB0RB_1RB1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1430_17 : ~halts (TM_from_str "1RB0RB_0RC1RB_0RD---_1LE0RD_0LE0LF_1RF1RG_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_0LD---_1RE0LD_0RE0RF_1LF1LG_1RE1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1430_18 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD0LC_0LE---_1RE0RF_1LG1RF_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD0RC_0RE---_1LE0LF_1RG1LF_0LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1430_19 : ~halts (TM_from_str "1RB0RB_1RC0RE_0RD1RC_1LE1RG_1LF1RA_0RD0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LE_0LD1LC_1RE1LG_1RF1LA_0LD0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1430_20 : ~halts (TM_from_str "1RB0RB_1RC1LG_1LD1RC_0LE0LD_1RE0RF_1LD1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RG_1RD1LC_0RE0RD_1LE0LF_1RD1LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1430_21 : ~halts (TM_from_str "1RB0RC_0RC0RG_1RD1RB_1LE1RD_0LF0LE_0RA1LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LG_1LD1LB_1RE1LD_0RF0RE_0LA1RE_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1430_22 : ~halts (TM_from_str "1RB0RC_0RC1RG_1RD1RC_1LE0RD_0LE0LF_1RA1LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1LG_1LD1LC_1RE0LD_0RE0RF_1LA1RF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1430_23 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF0RC_---1RG_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF0LC_---1LG_0RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1430_24 : ~halts (TM_from_str "1RB0RC_1LC0LG_1LD0LB_1RE1LD_1RF0RE_0LF0LA_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
