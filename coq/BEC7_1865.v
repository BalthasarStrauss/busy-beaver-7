(* BEC7_1865.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1865) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1865_00 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD0RG_1LE1RD_0LF0LE_0RA1LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LB_1LD0LG_1RE1LD_0RF0RE_0LA1RF_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1865_01 : ~halts (TM_from_str "1RB1LE_0RC0RF_0RD0RB_1LD0LE_0LA1LE_0RG1LC_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1865_02 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RA1LD_1LC---_1LF0LE_1LA1LF_1RB0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=1 *)
Lemma bec7_1865_03 : ~halts (TM_from_str "1RB1LE_1RC0LE_1LD0RC_0LD0RA_1LF---_1LB1RG_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RE_1RD0LC_0RD0LA_1RF---_1RB1LG_0LB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1865_04 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD0RG_0LG0LA_0LF1LE_1LB---_0RC0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1865_05 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD---_1LE1RB_1RF0LE_0LG0RF_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LC_1LD---_1RE1LB_1LF0RE_0RG0LF_0LE1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1865_06 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RD_0LA1LB_1RC0LE_1RG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0LD_0RA1RB_1LC0RE_1LG1LA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1865_07 : ~halts (TM_from_str "1RB1LE_1RC1LG_0LD0RC_1RB1LA_0RF1LG_---0LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1865_08 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD0RC_0LA1LD_0LB1LF_1RD0LF_---1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1865_09 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RD1LD_0LE1LD_1RA0LA_1LG---_1RD0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1865_10 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_1LE0LF_0LC---_1RG0LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1865_11 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD0RG_0LD0LE_1LE1RA_0LA0LF_0RC---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F C G [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1865_12 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_0LE0LG_1RC1LE_1LA---_1RG1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1865_13 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD1LC_0LE0RD_0LA1RE_1LG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_1865_14 : ~halts (TM_from_str "1RB1LF_0RC1RA_0LD0RD_1LE0RA_1RB0LE_---1RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LA_0RD0LD_1RE0LA_1LB0RE_---1LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1865_15 : ~halts (TM_from_str "1RB1LF_1LC---_1LD1RC_1LE0LD_1RF1LE_1RG0RG_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_1RD1LC_1RE0RD_1LF1RE_1LG0LG_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1865_16 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LC1RD_0LA0RE_1LA1RG_1RF1RB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RC1LD_0RA0LE_1RA1LG_1LF1LB_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1865_17 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE1LD_1LB1LC_1RA1LA_1RC0LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1865_18 : ~halts (TM_from_str "1RB1LF_1LC1RA_0LC1LD_1RD1RE_0RA1LA_---1RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0RC1RD_1LD1LE_0LA1RA_---1LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1865_19 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RE0LD_1LB0LD_0LG0RF_1RB0RE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_1LE0RD_1RB0RD_0RG0LF_1LB0LE_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_1865_20 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LF0LD_1RE0LD_0RE0RB_1LA---_1LG1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1865_21 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1LB_1RE1LD_0LC0RE_1LG0LA_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1865_22 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RA_1LF1LE_1RD0LF_1LA0RG_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1865_23 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RG_1RE0LE_1LF1LD_1LA1RD_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1865_24 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD0RB_1RA0LE_0LF0RB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
