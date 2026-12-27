(* BEC7_1978.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1978) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1978_00 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LD0LC_1RE1LG_1RA1RF_0RE---_0RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LB_1RD0RC_1LE1RG_1LA1LF_0LE---_0LG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1978_01 : ~halts (TM_from_str "1RB1LG_1LC1RD_0RD1RC_1RE0RC_1LF1RE_0LA0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_0LD1LC_1LE0LC_1RF1LE_0RA0RF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1978_02 : ~halts (TM_from_str "1RB1LG_1LC1RD_1RD1LC_0LE0RD_1LF0RB_0RB0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1978_03 : ~halts (TM_from_str "1RB1LG_1RC---_0LD1RB_1LD0RE_1LF1RE_1RG0LF_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_0RD1LB_1RD0LE_1RF1LE_1LG0RF_0RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1978_04 : ~halts (TM_from_str "1RB1LG_1RC0LG_1RD---_1RE1LD_0LF0RE_1RD1LB_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1978_05 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD---_1RE1RF_1LD0LG_1RC0LE_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1978_06 : ~halts (TM_from_str "1RB1LG_1RC0RC_0LD0RB_1RE1LC_1LF1RE_1LA0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1978_07 : ~halts (TM_from_str "1RB1LG_1RC0RD_1RD---_1RE1RD_1LF0RE_0LF0LG_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LD_1LD---_1LE1LD_1RF0LE_0RF0RG_1LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1978_08 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_0RA1LE_0LF0LE_1LA0LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1978_09 : ~halts (TM_from_str "1RB1LG_1RC1RA_0LD0RC_0RF1LE_1LD0LE_0RB1RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LA_0RD0LC_0LF1RE_1RD0RE_0LB1LB_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1978_10 : ~halts (TM_from_str "1RB1RA_0LC0RB_0RG1LD_1RA1LE_1RG0LF_0LE---_1RB1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1978_11 : ~halts (TM_from_str "1RB1RA_0RC1RE_1RD0RB_0LB1RC_1LF---_0RA0LG_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LE_1LD0LB_0RB1LC_1RF---_0LA0RG_1RF0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1978_12 : ~halts (TM_from_str "1RB1RA_0RC1RG_1LD0RC_0LD0LE_1RF1LE_1LE0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LG_1RD0LC_0RD0RE_1LF1RE_1RE0LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1978_13 : ~halts (TM_from_str "1RB1RA_1LC0LE_1RF1LD_1RB0LD_1LA0RC_1RE1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RE_1LF1RD_1LB0RD_1RA0LC_1LE1LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1978_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_0RB1RF_1RB1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC1RB_0LB1LF_1LB1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1978_15 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1LB1RF_0RG1RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1RB1LF_0LG1LC_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1978_16 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1RF0RA_0RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1LF0LA_0LG---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1978_17 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_0RG1LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_0LG1RA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1978_18 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RG1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LG1LE_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1978_19 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LA1LD_1RB0LD_0RA1RF_1RA0RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0RA1RD_1LB0RD_0LA1LF_1LA0LG_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1978_20 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LC1LD_0RE0LD_0LA1RA_1RG0RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_1RC1RD_0LE0RD_0RA1LA_1LG0LF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=00 d1=11 *)
Lemma bec7_1978_21 : ~halts (TM_from_str "1RB1RA_1LC1RF_0RE1LD_0LB0LD_---0RA_0RF0RG_1LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LF_0LE1RD_0RB0RD_---0LA_0LF0LG_1RC1LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D C [0;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=001 *)
Lemma bec7_1978_22 : ~halts (TM_from_str "1RB1RA_1RC1RE_1LD0RA_1LG0LE_---0LF_0LD1LC_1RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LE_1RD0LA_1RG0RE_---0RF_0RD1RC_1LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A F C [1] [1] [0;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1978_23 : ~halts (TM_from_str "1RB1RB_0LC0LG_1LE1LD_1LB---_1RF1LE_0RA0RF_1LB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1978_24 : ~halts (TM_from_str "1RB1RB_0RC0LF_1RD0RA_1RE0LG_1LB0RD_0LB1LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1LD0LA_1LE0RG_1RB0LD_0RB1RE_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
