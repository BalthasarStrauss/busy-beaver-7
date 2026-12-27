(* BEC7_446.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 446) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_446_00 : ~halts (TM_from_str "1RB1LG_1LC1RF_---0RD_1LA0LE_1LD0LD_0RF0RA_0LB0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat D F B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_446_01 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RB_0RE1RE_1LF0RE_0LF1RG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_0LD1LB_0LE1LE_1RF0LE_0RF1LG_0RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_446_02 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0LF_1RA1LE_1LF0LD_---1RA_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_446_03 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LA_0LE1LC_0LF1LD_1RG---_1RB1LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_446_04 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RE_0LA0LE_1RD1RF_0LB---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_446_05 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD---_1RE0LE_1LF0RF_0LB0LA_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_446_06 : ~halts (TM_from_str "1RB1LG_1RC1LE_1RD0RC_0LB0LF_1LF1RC_---1RA_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_446_07 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0LB_1LE0LE_1RF1LD_0LA0RF_---1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_446_08 : ~halts (TM_from_str "1RB1RA_0LC0RB_0RA1LD_1LC1LE_1RG0LF_0LE---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_446_09 : ~halts (TM_from_str "1RB1RA_0RC---_1LD0RC_0LD0LE_1RF1LE_1RC1RG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD0LC_0RD0RE_1LF1RE_1LC1LG_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_446_10 : ~halts (TM_from_str "1RB1RA_1LC0LE_0RA1LD_1LC0LD_0RG1RF_0RG---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RE_0LA1RD_1RC0RD_0LG1LF_0LG---_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_446_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LE0LD_0LC1LG_0RF---_1RF1LB_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RE0RD_0RC1RG_0LF---_1LF1RB_0LF0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1100 *)
Lemma bec7_446_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RD0LD_1LE1LB_1LF0LC_1LA0LG_0RA---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C B (@nil Sym) (@nil Sym) [1;1;1;0] [1;1;0;0] [1;1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_446_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_1RA0RF_0RG1RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC1RB_1LA0LF_0LG1LC_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_446_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1RA1RF_0RG1RC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1LA1LF_0LG1LC_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_446_15 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_1LA1RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1LF_1RA1LG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D [1] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_446_16 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LA0RF_1RG1RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RA0LF_1LG1LA_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_446_17 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_0RG1RC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_0LG1LC_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_446_18 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_1RE0RF_0RG---_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_1LE0LF_0LG---_1LD0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_446_19 : ~halts (TM_from_str "1RB1RA_1LC1LA_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RA_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_446_20 : ~halts (TM_from_str "1RB1RA_1LC1LB_1LD0LD_1RE1LC_0RF0RE_---1RG_1LA1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_446_21 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RB1LD_0LB0LG_1RF0LE_0RF0RA_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_446_22 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RB_1LF0LE_0LD1LC_0LA---_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0LB_1RF0RE_0RD1RC_0RA---_1LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_446_23 : ~halts (TM_from_str "1RB1RB_1RC0RE_0RD1RC_1LE1RA_1LF0RG_1RC0LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LE_0LD1LC_1RE1LA_1RF0LG_1LC0RF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_446_24 : ~halts (TM_from_str "1RB1RB_1RC1RB_1LD0RB_1RF0LE_0LD1LC_---1RG_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LB_1RD0LB_1LF0RE_0RD1RC_---1LG_0RA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
