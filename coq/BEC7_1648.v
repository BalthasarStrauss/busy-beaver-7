(* BEC7_1648.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1648) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1648_00 : ~halts (TM_from_str "1RB0RA_1LC1RF_---0LD_1LE1LF_1RF1LG_0LC0RA_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1648_01 : ~halts (TM_from_str "1RB0RA_1RC0LE_0RD0RG_1LD0LE_1LF1LE_1RG0LD_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1648_02 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD0RA_0RF0LE_0LG1LC_---0LE_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1648_03 : ~halts (TM_from_str "1RB0RB_0LC0RA_1LF1LD_1LE---_0LB1RF_1RB1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1648_04 : ~halts (TM_from_str "1RB0RB_0RC0RE_1LD0RC_0LD1RE_1LF1LG_1RF1LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0LE_1RD0LC_0RD1LE_1RF1RG_1LF1RE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1648_05 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LD0LD_1LE0LF_1RA1LD_1LG---_1LC1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1648_06 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD0LC_1RE0RG_0RF---_0RD1LG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD0RC_1LE0LG_0LF---_0LD1RG_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1648_07 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD0RA_0RE1LD_1RF0LC_1RC0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD0LA_0LE1RD_1LF0RC_1LC0LG_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D [1] [1] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1648_08 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1RE0LE_0RB0RF_1RE0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1LE0RE_0LB0LF_1LE0LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0110 *)
Lemma bec7_1648_09 : ~halts (TM_from_str "1RB0RB_1RC0LG_0RD0LF_1RE1RA_0RF---_1LA0RA_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RG_0LD0RF_1LE1LA_0LF---_1RA0LA_0RB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C B B (@nil Sym) (@nil Sym) [0;1;1;0] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1648_10 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LD0RF_0LE1LD_1RA0LD_---1LG_0LF0RD") c0.
Proof. solve_bec7_vm 1000%N 4%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1648_11 : ~halts (TM_from_str "1RB0RC_0RC1RB_0LD1LD_1RE0LD_1LC0RF_0RG1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1LB_0RD1RD_1LE0RD_1RC0LF_0LG1LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1648_12 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF1RG_0LA1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF1LG_0RA1LF_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1648_13 : ~halts (TM_from_str "1RB0RC_1RC---_0RD1RC_1LE1RD_0LF0LE_1RG1LF_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_0LD1LC_1RE1LD_0RF0RE_1LG1RF_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1648_14 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RB_0LE0LD_1RE0RF_1RC1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1RD1LB_0RE0RD_1LE0LF_1LC1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=001 *)
Lemma bec7_1648_15 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_1LG0LE_0RC1LF_1LE1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RB1LA_1RG0RE_0LC1RF_1RE1RD_0RE---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A E (@nil Sym) (@nil Sym) [0;1;1] [0;0;1] [1;1;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1648_16 : ~halts (TM_from_str "1RB0RC_1RC0RG_1LD0RF_0LD1LE_1RE1RA_0RC1LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LG_1RD0LF_0RD1RE_1LE1LA_0LC1RB_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1648_17 : ~halts (TM_from_str "1RB0RC_1RC1LF_1LD0RA_0RD0LE_0LF1LC_1LB0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1648_18 : ~halts (TM_from_str "1RB0RD_0LC0LG_1LD1LB_1RE1LD_1RF0RE_0LC0LA_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1648_19 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RA1LC_1RE1RD_1LF0RE_0LF0LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LG_1LA1RC_1LE1LD_1RF0LE_0RF0RC_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1648_20 : ~halts (TM_from_str "1RB0RD_0RC0RD_1LA1RC_1LE1RD_0LF0LE_---0LG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LD_1RA1LC_1RE1LD_0RF0RE_---0RG_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1648_21 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RF_1LE0RG_0LF0LE_0RA1RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LF_1RE0LG_0RF0RE_0LA1LA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1648_22 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA1LB_1RC0RD_0RF0LF_1RG---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1648_23 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LF1LD_1LE0LG_1RB1LD_1RA0RB_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1648_24 : ~halts (TM_from_str "1RB0RD_1LC1LD_1LE1LA_---0LB_1RF1LE_1RG0RF_0LC1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.
