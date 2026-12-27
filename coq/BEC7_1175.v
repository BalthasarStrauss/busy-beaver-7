(* BEC7_1175.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1175) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1175_00 : ~halts (TM_from_str "1RB0RB_0RC0RB_1LC0LD_1LE1LF_1RA1LD_0LG0RF_1LB---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1175_01 : ~halts (TM_from_str "1RB0RB_0RC1RB_1RD1RG_1LE1RD_0LF0LE_1RA1LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1LD1LG_1RE1LD_0RF0RE_1LA1RF_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1175_02 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LC1RD_0RG0LE_1LD1LF_0RC---_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LB_0RC1LD_0LG0RE_1RD1RF_0LC---_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1175_03 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LE1LD_0LE1LC_1RA0LF_1LG0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1175_04 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1LA1LE_1LD1RF_1RG0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1RA1RE_1RD1LF_1LG0LE_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1175_05 : ~halts (TM_from_str "1RB0RB_1RC0RC_1RD0RB_1LE0LA_0LG1LF_0LF0LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LC_1LD0LB_1RE0RA_0RG1RF_0RF0RD_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1175_06 : ~halts (TM_from_str "1RB0RC_0LA0RB_1LD1LF_0LE1LD_1RA1LC_1LD0LG_---0LC") c0.
Proof. solve_bec7_vm 1000%N 4%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1175_07 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD1RC_1LA0LD_0RF1LE_0LG1RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD1LC_1RA0RD_0LF1RE_0RG1LF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1175_08 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF1LE_1LG1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF1RE_1RG1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1175_09 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE1RD_1LB1RF_1LA1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE1LD_1RB1LF_1RA1LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1175_10 : ~halts (TM_from_str "1RB0RC_1RC0LG_1LD0RB_1RF0LE_0LD1LC_0RG0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RG_1RD0LB_1LF0RE_0RD1RC_0LG0LB_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1175_11 : ~halts (TM_from_str "1RB0RC_1RC1LG_0LD0RA_0LG0LE_---1LF_1LD0LA_1LB1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1175_12 : ~halts (TM_from_str "1RB0RC_1RC1RA_0RD0RG_1LE1RD_0LF0LE_1RB1LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LA_0LD0LG_1RE1LD_0RF0RE_1LB1RF_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1175_13 : ~halts (TM_from_str "1RB0RD_0LC1RE_1RD1LC_0RA1LA_1RA0LF_1LE1LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1175_14 : ~halts (TM_from_str "1RB0RD_0RC1RB_0LD1RG_1RE0RF_1LE1LF_1RB0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_0RD1LG_1LE0LF_1RE1RF_1LB0RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1175_15 : ~halts (TM_from_str "1RB0RD_1LC0LB_0RA1LB_1RG0LE_1RF0RE_1LB1RE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_0LA1RB_1LG0RE_1LF0LE_1RB1LE_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1175_16 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RA0LB_1RE---_0LA0RE_1LG1RC_0LD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1175_17 : ~halts (TM_from_str "1RB0RD_1LC1RB_1RD0LC_0LE0RD_0RF1LC_1RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1LD0RC_0RE0LD_0LF1RC_1LG---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1175_18 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RF0RD_1LE1RD_1LA0LE_---1RG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_0LF0LD_1RE1LD_1RA0RE_---1LG_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1175_19 : ~halts (TM_from_str "1RB0RD_1LC1RF_---0RD_1LE1RD_1LA0LE_0RG1LF_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_---0LD_1RE1LD_1RA0RE_0LG1RF_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1175_20 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LD---_0RG1LE_0LD0RF_1LB1RF_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RB_1RD---_0LG1RE_0RD0LF_1RB1LF_1LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1175_21 : ~halts (TM_from_str "1RB0RD_1RC0RC_0LD0RB_1LF1LE_1LG1LC_1RC---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1175_22 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LA0LC_1LC1RD_1RF0RG_0LA1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LE_1RA0RC_1RC1LD_1LF0LG_0RA1LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1175_23 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_0LE---_1RF1LF_1LG0LF_1LA0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1175_24 : ~halts (TM_from_str "1RB0RD_1RC1RD_0RD---_1LE0RB_1LF1RE_0RG0LF_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LD_0LD---_1RE0LB_1RF1LE_0LG0RF_0RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
