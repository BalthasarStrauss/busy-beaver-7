(* BEC7_1688.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1688) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1688_00 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RC_0LE0LD_1RA0RC_---1LA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LC_0RE0RD_1LA0LC_---1RA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1688_01 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD1LB_1LE0LE_1LF0LD_1RC1LE_---0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1688_02 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_1LB1RE_1RA1LF_0RA1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_1RB1LE_1LA1RF_0LA1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1688_03 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RE0LD_1RA0LC_0RF---_1LA1RG_0RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LE0RD_1LA0RC_0LF---_1RA1LG_0LF1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1688_04 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_0RE1LB_---1RF_1LB1RD_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RC_0LE1RB_---1LF_1RB1LD_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1688_05 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_1LE1RF_0RE0LB_1LD0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_1RE1LF_0LE0RB_1RD0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1688_06 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0LE0RD_0RF1RB_1RA---_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0RE0LD_0LF1LB_1LA---_0LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1688_07 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD1RC_0RE0LD_1LC1RF_1LA0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD1LC_0LE0RD_1RC1LF_1RA0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1688_08 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LE1RD_1LE1RD_0RB0LE_0LC0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RE1LD_1RE1LD_0LB0RE_0RC0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1688_09 : ~halts (TM_from_str "1RB0RG_1RC0LA_1LD1RC_1LE0LD_0RE1RF_0RA0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RA_1RD1LC_1RE0RD_0LE1LF_0LA0RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_1688_10 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LD0RG_1LB0LE_0LD1LF_1LA0LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1688_11 : ~halts (TM_from_str "1RB0RG_1RC0RB_1LD1RC_0RA0LE_0LD1LF_1LE0RA_0RC---") c0.
Proof. solve_bec7_vm 1000%N 4%nat E B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1688_12 : ~halts (TM_from_str "1RB0RG_1RC0RG_1LD0RB_1RF0LE_0LD1LC_---1RG_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LG_1RD0LB_1LF0RE_0RD1RC_---1LG_0RA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=0001 *)
Lemma bec7_1688_13 : ~halts (TM_from_str "1RB0RG_1RC1LE_1RD0RA_1LE1RA_0LB0LF_1LB0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RE_1LD0LA_1RE1LA_0RB0RF_1RB0RF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A F F [1] [0] [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1688_14 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0RB_1RB0LE_0LD1LC_0LA1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0LB_1LB0RE_0RD1RC_0RA1LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=10 *)
Lemma bec7_1688_15 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD0LF_---1RE_0LF0LC_1LG1LE_1RA0RB") c0.
Proof. solve_becpos7_vm 1000%N 0%nat F G (@nil Sym) (@nil Sym) [0;1] [1;0] [0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1688_16 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RD_1RE1RD_1LF0RE_0LF0LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LD_1LE1LD_1RF0LE_0RF0RG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1688_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LE_1LF0LE_1LG1RC_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1688_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LG_1LF0LE_1LA1RC_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1688_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0RE1LF_1RF0LE_1RA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1688_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RC0LE_1LF0LG_1LA0LE_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1688_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RD1RD_0LE0LF_1RA1LD_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1688_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1LD_1LE0LF_1RA1LG_0LD0LA_---1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1688_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LC0LE_1LG0LF_---1LE_0RA1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1688_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_0RC---_1RA0LG_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
