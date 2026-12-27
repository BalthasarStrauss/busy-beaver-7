(* BEC7_1145.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1145) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=10 *)
Lemma bec7_1145_00 : ~halts (TM_from_str "1RB1RE_1RC---_0RD0RG_0LE1LD_1LF0RE_0RG0LF_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_0LD0LG_0RE1RD_1RF0LE_0LG0RF_0RA0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C F F [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1145_01 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1RC_0RE0LD_0LF1RG_1LD0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1LC_0LE0RD_0RF1LG_1RD0RA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1145_02 : ~halts (TM_from_str "1RB1RE_1RC1LF_1RD1LC_1LE0RD_0LB0LA_1RG0LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1145_03 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RA0RD_1LE1RD_1LC0LE_0RB1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LB_1LA0LD_1RE1LD_1RC0RE_0LB1LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1145_04 : ~halts (TM_from_str "1RB1RF_0RC0RB_1LD0RA_1LE---_0LE0LF_1RB0RG_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LB_1RD0LA_1RE---_0RE0RF_1LB0LG_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [1] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1145_05 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_1LE1RB_1RB0LE_1LD0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LA_1RE1LB_1LB0RE_1RD0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1145_06 : ~halts (TM_from_str "1RB1RF_0RC1RC_0RD1RG_1LE1RD_0LE1LA_1LE0RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LC_0LD1LG_1RE1LD_0RE1RA_1RE0LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1145_07 : ~halts (TM_from_str "1RB1RF_1LC---_0LF0LD_1LE1LB_1LC0LE_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1145_08 : ~halts (TM_from_str "1RB1RF_1LC0LF_0RA0RD_---1LE_1LF1RG_1RD0LB_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RF_0LA0LD_---1RE_1RF1LG_1LD0RB_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1145_09 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LA0LD_0LE1LB_0RF0LD_1RG---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0RA0RD_0RE1RB_0LF0RD_1LG---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1145_10 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RE0LD_0LC0RE_1LB0RA_0RD---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0LE0RD_0RC0LE_1RB0LA_0LD---_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1145_11 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LD0LC_1LE1LC_1RF1LG_0RC0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1RD0RC_1RE1RC_1LF1RG_0LC0LA_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1145_12 : ~halts (TM_from_str "1RB1RF_1RC---_0LD0LC_0RB1RE_1LD0RF_1LG0RA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_0RD0RC_0LB1LE_1RD0LF_1RG0LA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1145_13 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LD1LE_0LA1LC_1RB1LE_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1145_14 : ~halts (TM_from_str "1RB1RF_1RC0RC_1LD0LE_0RE0LD_1LC1RA_0RG---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LC_1RD0RE_0LE0RD_1RC1LA_0LG---_0RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1145_15 : ~halts (TM_from_str "1RB1RF_1RC0RE_1RD0LB_0LE---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LE_1LD0RB_0RE---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1145_16 : ~halts (TM_from_str "1RB1RF_1RC0RE_1RD1LB_1RE---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LE_1LD1RB_1LE---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1145_17 : ~halts (TM_from_str "1RB1RF_1RC1LG_0RD0LA_0LE0RC_1LA1LF_---0LE_0LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1145_18 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0RB_1RA0LE_0LD1LC_---1RA_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD0LB_1LA0RE_0RD1RC_---1LA_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1145_19 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD1LE_1LB1RD_0RE1RF_---0RG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD1RE_1RB1LD_0LE1LF_---0LG_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1145_20 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LA1RC_1RE0LG_1RF---_0LF0LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LD_1RA1LC_1LE0RG_1LF---_0RF0RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1145_21 : ~halts (TM_from_str "1RB1RG_0RC0RG_0LD---_0LD0LE_1RA1RF_1LD0RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LG_0RD---_0RD0RE_1LA1LF_1RD0LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1145_22 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC1LB_0RB1RF_0LA1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC1RB_0LB1LF_0RA1LE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1145_23 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LD1LC_1RA0LE_1LF0RE_0LA---_1LA0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1145_24 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0LC1LD_1RA1RF_1RB1RF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LE0RD_0RC1RD_1LA1LF_1LB1LF_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
