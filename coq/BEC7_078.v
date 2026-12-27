(* BEC7_078.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 78) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_078_00 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_0LE0RD_1LF1LA_0LA0LG_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_078_01 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_1RE1LF_1LF1LA_0LA1LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_078_02 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RD_1LA0RC_0LF0LF_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_078_03 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1LF_0LE0LD_1RE0RB_1LA1RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1RF_0RE0RD_1LE0LB_1RA1LG_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_078_04 : ~halts (TM_from_str "1RB0LF_0LC---_1RD1LC_0LE0RD_1RC1LA_1LE0LG_1RG1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_078_05 : ~halts (TM_from_str "1RB0LF_0LC0LE_1RD1LB_0RD1RA_0LA0LG_1RD0LF_---0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_078_06 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LE1LA_0RB1RA_1LF---_1LA1LG_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_078_07 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF1LD_1LE1LE_1LC---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_078_08 : ~halts (TM_from_str "1RB0LF_0LC1RF_0LE0LD_1LB0LG_1LA1LE_0RA0RF_0RB---") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_078_09 : ~halts (TM_from_str "1RB0LF_0RC0LG_0RD1RA_0LE1LB_1RF---_1LB1RE_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_0LD1LA_0RE1RB_1LF---_1RB1LE_1RC0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_078_10 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1LA_0LE1LF_0RA1LC_1LD1RG_---0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_078_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RC1LA_1RE1RD_1LF0RC_---1LG_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_0LC1RA_1LE1LD_1RF0LC_---1RG_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_078_12 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RG0RD_1LA1LE_1LF---_1LA1LD_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_078_13 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RA1LD_1LE1LB_1LF---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_078_14 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RC_0LE0LA_1LD1LG_1LB0LE_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_078_15 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1LG1RE_1LA---_1LE0RB_0RF0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_078_16 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1LA_1LB0LG_---1LB") c0.
Proof. solve_bec7_vm 1000%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_078_17 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0RE_1LE---_1LA0RG_0LA1LF_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD0LE_1RE---_1RA0LG_0RA1RF_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_078_18 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD0LF_1RE1RD_1LA0RD_0LC1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD0RF_1LE1LD_1RA0LD_0RC1RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_078_19 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RD1LC_1RE0RD_0LE1LF_0LA0RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_078_20 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RD1LC_1RE0RD_0LE1LF_0LA1RD_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=001 *)
Lemma bec7_078_21 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1LA_1LE---_0LF1LD_1LA1RF_0LF0RB") c0.
Proof. solve_becpos7_vm 1000%N 0%nat G B (@nil Sym) (@nil Sym) [1;0;1] [0;0;1] [0;1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_078_22 : ~halts (TM_from_str "1RB0LG_1RC0RE_1RD0LB_1LE---_1LA0RF_1RE1RF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LE_1LD0RB_1RE---_1RA0LF_1LE1LF_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_078_23 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LG0LF_0RE---_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_078_24 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_1RD0LF_1LA0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.
