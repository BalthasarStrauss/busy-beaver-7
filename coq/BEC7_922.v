(* BEC7_922.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 922) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_922_00 : ~halts (TM_from_str "1RB1LE_1LC1RA_1LD0LC_1LA1LD_1RG1RF_1RC0RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_1RD0RC_1RA1RD_1LG1LF_1LC0LE_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_922_01 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RE_0LD0LA_0RF1RG_1RA1RG_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LE_0RD0RA_0LF1LG_1LA1LG_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=010 *)
Lemma bec7_922_02 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD0RE_1LA0LD_0LF0LG_1RA1RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD0LE_1RA0RD_0RF0RG_1LA1LD_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1;0] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_922_03 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RG_0LA1LB_1RC0LE_0RG1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD1LG_0RA1RB_1LC0RE_0LG1LA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_922_04 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0RC_0LA1RA_1LF1RB_0LG---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_922_05 : ~halts (TM_from_str "1RB1LF_0LC0LF_1RD1LB_1RE1LD_0LC0RE_1LG0LA_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=10 d1=11 *)
Lemma bec7_922_06 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LB0LD_1LA1LD_0RF0RE_0LG1RC_1LC---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D E F [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=01 d1=01 *)
Lemma bec7_922_07 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RE0LD_1LB1RC_0RA0RF_1RG1RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LE0RD_1RB1LC_0LA0LF_1LG1LA_---0RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_922_08 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RF1LD_0RB0RD_---1RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0LF1RD_0LB0LD_---1LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_922_09 : ~halts (TM_from_str "1RB1LF_1LC1LA_1LE1LD_1LE---_1RF0LC_1LB0RG_0RF1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_922_10 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RE_0LE1LB_1LA0RC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_922_11 : ~halts (TM_from_str "1RB1LG_0LB0LC_1LD1LC_1RE0LA_---1RF_1LD0RF_1RC0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_922_12 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0LA_1RC1LE_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_922_13 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RC_1LE0LA_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_922_14 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LC0LD_1LA1LE_---0LF_1LB1LA_1LA0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=10 d1=11 *)
Lemma bec7_922_15 : ~halts (TM_from_str "1RB1LG_0RC1RC_1LD0RB_1LE0LG_1LA0LF_0RG---_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_922_16 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD1RD_0RB---_1LF1RB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LE_1RD1LD_0LB---_1RF1LB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_922_17 : ~halts (TM_from_str "1RB1LG_1LC0LD_0RD0LB_1RF1LE_1LD---_1RG0RG_0LA0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_922_18 : ~halts (TM_from_str "1RB1LG_1LC0LF_1LA1RD_1RE1LD_0RF0RE_0LB0LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_922_19 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RD1LC_1RE0RD_0LF0LB_0LA1LE_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_922_20 : ~halts (TM_from_str "1RB1LG_1LC1LE_1LD1LB_0RB0LG_1RF0LE_0RF0RB_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_922_21 : ~halts (TM_from_str "1RB1LG_1LC1LF_0LF1LD_1RE1LD_1RC0RE_0LA1LC_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_922_22 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RD1LC_1RE0RD_0LF1LC_0LA1LE_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_922_23 : ~halts (TM_from_str "1RB1LG_1RC---_0LD1RB_0RE1RE_1LF0RE_0LF1RG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_0RD1LB_0LE1LE_1RF0LE_0RF1LG_0RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_922_24 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RB_1RE1RC_1LF0RE_0LF0LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_0LD1LB_1LE1LC_1RF0LE_0RF0RG_0RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
