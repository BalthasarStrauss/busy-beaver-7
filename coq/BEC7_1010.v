(* BEC7_1010.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1010) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1010_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD---_0LE1LA_1LF0LE_1LA1LG_1RE1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1010_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RC_1LD0LE_1LE0LF_1LA1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1010_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1LA1LE_0LG0LF_1LD---_1LD0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1010_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LE_1LF0RE_0LC1RD_1LG1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1010_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_0LE1LD_1LF0LE_1LA1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1010_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1RA1LE_0LG0LF_1LD---_1LD0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1010_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RC_1LA1LE_0LG0LF_0RE1LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1010_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RG_1LA1LE_0LF0RB_1LC0LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1010_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD1RG_1LE---_0LG0LF_1LA1LE_1RC1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1010_09 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD---_0LD1RE_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD---_0RD1LE_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1010_10 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA---_1RE0RE_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_1RA---_1LE0LE_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1010_11 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD1RC_1LE0RC_0LE1LF_0LB1RA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_0LD1LC_1RE0LC_0RE1RF_0RB1LA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1010_12 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LD1RC_0RB0LD_1LC0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LE_1RD1LC_0LB0RD_1RC0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1010_13 : ~halts (TM_from_str "1RB1LB_1RC---_1RD1RG_1LE0RC_0RA0LF_0LE1LD_1RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC---_1LD1LG_1RE0LC_0LA0RF_0RE1RD_1LD1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1010_14 : ~halts (TM_from_str "1RB1LB_1RC0RE_1RD1LE_0LA0RD_1LC0LF_1LG0LC_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1010_15 : ~halts (TM_from_str "1RB1LC_0LA0LB_1RD0LA_1LG1RE_0RF---_0RC0RF_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_1LD0RA_1RG1LE_0LF---_0LC0LF_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1010_16 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0LC_1RE0RC_0RB1RF_1RE0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA0RC_1LE0LC_0LB1LF_1LE0LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1010_17 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0LC_1RE0RC_0RB1RF_1RE1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA0RC_1LE0LC_0LB1LF_1LE1LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_1010_18 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LD0LE_1RA0RD_0LF0LG_0RD1LE_0RB---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C D (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1010_19 : ~halts (TM_from_str "1RB1LC_0LA1RG_1LD0LE_0LE---_0LF0LC_1LA1LF_0RA0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G G [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1010_20 : ~halts (TM_from_str "1RB1LC_0LC1LE_0LA1RD_1LB---_1RF1LE_0RG0RF_0LD0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1010_21 : ~halts (TM_from_str "1RB1LC_0RC0RB_0LD1LG_1LE---_1RA0LF_0RB1LD_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1010_22 : ~halts (TM_from_str "1RB1LC_0RC0RB_0LD1LG_1LE---_1RA0LF_1RA1LD_0LE1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1010_23 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RD_1LF1RG_0LD0LA_---1RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1010_24 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RG_1LE0LF_1LF1RA_---0RD") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D G [1] [0] [0;1] [1;1] 5000%N. Qed.
