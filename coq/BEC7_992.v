(* BEC7_992.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 992) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_992_00 : ~halts (TM_from_str "1RB1LG_1LC0RE_---0LD_1RA1LD_0RF0RB_1LE0LD_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_992_01 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LA1LD_0LE0RA_1LC0LD_1RE0RF_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_992_02 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD1RC_0RE0LD_1LF0RA_0LC1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD1LC_0LE0RD_1RF0LA_0RC1LA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_992_03 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RD1LC_1RE0RD_0LB0LG_0LG---_0LA1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_992_04 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RD1LC_1RE0RD_0LB1LC_0LG---_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_992_05 : ~halts (TM_from_str "1RB1LG_1LC1RB_1RD0LC_0LE0RD_0RF1LC_1RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LB_1LD0RC_0RE0LD_0LF1RC_1LG---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_992_06 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LD1RC_1LA0LD_0RF0LC_1RA0RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_1RD1LC_1RA0RD_0LF0RC_1LA0LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_992_07 : ~halts (TM_from_str "1RB1LG_1RC0LE_1RD1LA_1RE---_1LF0RE_0LC1LF_1LF0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_992_08 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RF_---0RE_1LA1LF_0LG0LD_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_992_09 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_1RB1LE_0RE0LF_1LA1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_992_10 : ~halts (TM_from_str "1RB1LG_1RC1LD_0LB0RC_0LG1LE_1RF1LE_1RC0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_992_11 : ~halts (TM_from_str "1RB1RA_0RC1RG_1LD0RC_0LD0LE_1RF1LE_1LE0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LG_1RD0LC_0RD0RE_1LF1RE_1RE0LA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_992_12 : ~halts (TM_from_str "1RB1RA_1LC0LB_1LD1LB_1LE0RF_0RF---_1RA1RG_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RB_1RD1RB_1RE0LF_0LF---_1LA1LG_0LE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_992_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LE1LD_0RE0LD_0LA1RF_0RA1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RE1RD_0LE0RD_0RA1LF_0LA1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1;0] [1;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_992_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RF0LD_0LE1LB_1RA0LD_1RG0LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LF0RD_0RE1RB_1LA0RD_1LG0RF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D B [1] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_992_15 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_0RG0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_0LG0RG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_992_16 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1LA0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1RA0LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_992_17 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF1RG_1RA0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF1LG_1LA0RD_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_992_18 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RF1LD_1RB0LD_0RB1LC_---1RG_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LF1RD_1LB0RD_0LB1RC_---1LG_1RA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=01 *)
Lemma bec7_992_19 : ~halts (TM_from_str "1RB1RA_1LC1LA_1LD0LC_0RE0RF_1LB1RD_0RD1RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RA_1RD0RC_0LE0LF_1RB1LD_0LD1LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_992_20 : ~halts (TM_from_str "1RB1RA_1LC1RA_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LA_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_992_21 : ~halts (TM_from_str "1RB1RA_1LC1RA_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LA_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_992_22 : ~halts (TM_from_str "1RB1RA_1RC0RC_1LD1LF_0LE0LD_1RE0RB_1RF1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LC_1RD1RF_0RE0RD_1LE0LB_1LF1LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_992_23 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0RB_1RF0LE_0LD1LC_---1RA_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD0LB_1LF0RE_0RD1RC_---1LA_0RA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_992_24 : ~halts (TM_from_str "1RB1RA_1RC1LC_1LD0RC_0LD0LE_1RF1LE_---0RG_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RC_1RD0LC_0RD0RE_1LF1RE_---0LG_1RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
