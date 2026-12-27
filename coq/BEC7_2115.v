(* BEC7_2115.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2115) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2115_00 : ~halts (TM_from_str "1RB1LG_1LC---_0RF1RD_1RF0LE_1LD1LE_1LA0RC_1LD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_2115_01 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD0RB_1RE0LF_0RE1RC_1RG---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2115_02 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RD1LC_1RE0RD_0LE1LF_0LG1LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2115_03 : ~halts (TM_from_str "1RB1LG_1LC1LF_0LB1LD_1RE1LD_1RC0RE_0LG---_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_2115_04 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_0LE1RF_1LB0RA_0RE1RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_0RE1LF_1RB0LA_0LE1LC_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2115_05 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LA0LD_0LE1LD_1RF1LE_0RB0RF_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2115_06 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RB_1RE1RC_1LF1RE_0LA0LF_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_0LD1LB_1LE1LC_1RF1LE_0RA0RF_0RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_2115_07 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RG_1LE1RD_---0LF_1LA0LD_1LA1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2115_08 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_0RA1LE_1RF1LE_1LA0LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2115_09 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_1RB1LE_0LF0RD_1LA0LG_---0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2115_10 : ~halts (TM_from_str "1RB1LG_1RC1LE_1RD0RC_0LB0LE_1LF1RC_---1RA_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_2115_11 : ~halts (TM_from_str "1RB1LG_1RC1RA_0LD0RC_0RF1LE_1RC0LE_1RA---_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LA_0RD0LC_0LF1RE_1LC0RE_1LA---_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2115_12 : ~halts (TM_from_str "1RB1LG_1RC1RF_0RD0RC_1LD0LE_1LB0LB_1LE1LA_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2115_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_0RC1RF_1LA1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC1RB_0LC1LF_1RA1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2115_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1RF1RG_1RG---_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1LF1LG_1LG---_1LB1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2115_15 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LF0RA_1RG1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RF0LA_1LG1LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2115_16 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RA1RF_1RG0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LA1LF_1LG0LA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2115_17 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RG0LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LG0RA_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2115_18 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF1RG_---0RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF1LG_---0LG_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_2115_19 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0RG0RF_0RG---_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0LG0LF_0LG---_1LD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_2115_20 : ~halts (TM_from_str "1RB1RA_1LC1LB_1RD0LC_0RD0RE_0LF1RA_1LG0RA_1LE---") c0.
Proof. solve_bec7_vm 1000%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2115_21 : ~halts (TM_from_str "1RB1RA_1LC1LG_---1LD_1RE0LD_1LC0RF_0RA1RG_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RG_---1RD_1LE0RD_1RC0LF_0LA1LG_1RA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2115_22 : ~halts (TM_from_str "1RB1RA_1LC1LG_1RG1LD_1LE0LD_0RF1RF_0RB1LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RG_1LG1RD_1RE0RD_0LF1LF_0LB1RA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2115_23 : ~halts (TM_from_str "1RB1RA_1RC1LG_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RG_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2115_24 : ~halts (TM_from_str "1RB1RB_0RC0RB_1RD1RG_1LE1RD_0LF0LE_0RA1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LB_1LD1LG_1RE1LD_0RF0RE_0LA1RE_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.
