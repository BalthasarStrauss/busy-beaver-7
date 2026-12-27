(* BEC7_840.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 840) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_840_00 : ~halts (TM_from_str "1RB1LG_1LB1RC_0LG1LD_1RE1LD_1RF0RE_0LF1LC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_840_01 : ~halts (TM_from_str "1RB1LG_1LC0LA_1LE1LD_0LB0RF_1RF1LC_1LE0RD_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_840_02 : ~halts (TM_from_str "1RB1LG_1LC0LD_1LF0LD_1RE0LD_0RE0RB_0LA---_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_840_03 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RE0LD_0LC1RF_1LB0RD_1RE---_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LE0RD_0RC1LF_1RB0LD_1LE---_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_840_04 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_1LB1RE_---1RF_0RG1LB_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_1RB1LE_---1LF_0LG1RB_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_840_05 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LF0LD_1RE0LD_0RE0RB_0LA1LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_840_06 : ~halts (TM_from_str "1RB1LG_1LC1RG_1LF0LD_1RE0LD_0RE0RB_0LA---_1LA1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_840_07 : ~halts (TM_from_str "1RB1LG_1RC---_0LC0LD_1RE1LD_1LF0RE_0RG0LG_0LA0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_840_08 : ~halts (TM_from_str "1RB1LG_1RC---_0LC1LD_0LG1LE_1RF1LE_1RC0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_840_09 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RB_1RG1LE_1LF1LB_0LG---_1LA0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_840_10 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RE_0RC1LD_---1RF_1RC0LA_1LA1LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_840_11 : ~halts (TM_from_str "1RB1LG_1RC1LD_1RD0RF_1LB1LE_---0LA_1LC0RC_0LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_840_12 : ~halts (TM_from_str "1RB1RA_0LC0RF_1LD1RC_---1LE_1RB0LE_0RA1RG_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC0LF_1RD1LC_---1RE_1LB0RE_0LA1LG_1RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_840_13 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RC_0LD0LE_1RF1LE_1RA0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD0LC_0RD0RE_1LF1RE_1LA0LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_840_14 : ~halts (TM_from_str "1RB1RA_1LC---_0LC0LD_1RE1LD_1LA0RF_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC---_0RC0RD_1LE1RD_1RA0LF_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_840_15 : ~halts (TM_from_str "1RB1RA_1LC0LE_0LG1LD_0RE0LD_0LF0RA_1LB---_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RE_0RG1RD_0LE0RD_0RF0LA_1RB---_0LD0RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_840_16 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1RF1RG_1RG---_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1LF1LG_1LG---_0RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_840_17 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_1RD1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1LF_1LD1LG_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_840_18 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF0RG_1RA0RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF0LG_1LA0LB_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_840_19 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LE0RD_1LB1RF_0LC1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RE0LD_1RB1LF_0RC1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_840_20 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RA0RF_1RG1RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LA0LF_1LG1LA_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_840_21 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF1RG_---0LC_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF1LG_---0RC_1RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_840_22 : ~halts (TM_from_str "1RB1RA_1LC1LA_1RD1RC_1LE0RC_0RB0LF_0LG1LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RA_1LD1LC_1RE0LC_0LB0RF_0RG1RD_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_840_23 : ~halts (TM_from_str "1RB1RA_1LC1LF_0RE1LD_0LB0LG_0RE0RA_1RE0LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_840_24 : ~halts (TM_from_str "1RB1RA_1RC---_1LD0LA_0LE0LD_1RE0RF_0LG1RF_0RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC---_1RD0RA_0RE0RD_1LE0LF_0RG1LF_0LB0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
