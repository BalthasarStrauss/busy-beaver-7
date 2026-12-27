(* BEC7_1206.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1206) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1206_00 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD0RC_0LA1RA_1LF1RC_---0LG_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1206_01 : ~halts (TM_from_str "1RB1LF_0LB1RC_0LD0RC_0RA1LE_1LA1LD_1LG0LA_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1206_02 : ~halts (TM_from_str "1RB1LF_0LC0LB_1RD0RD_1RE1LD_0LA0RE_0LB1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1206_03 : ~halts (TM_from_str "1RB1LF_0LC0RE_0LD1LC_1RA1RF_1RB0RE_1LA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_1206_04 : ~halts (TM_from_str "1RB1LF_0RC0LG_0LD1RG_1LE---_1LF1LC_0LA0RB_0LF1RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat F C G [1] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1206_05 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LF1LC_1LA0RG_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1206_06 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LC0LD_1LA1LE_---0RC_1LA0RG_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1206_07 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RC_1LE0LE_0LA1LE_1LG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=10 *)
Lemma bec7_1206_08 : ~halts (TM_from_str "1RB1LF_0RC1RA_0LD0RD_1LE0RA_1RB0LE_1LG1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LA_0RD0LD_1RE0LA_1LB0RE_1RG1LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=01 *)
Lemma bec7_1206_09 : ~halts (TM_from_str "1RB1LF_0RC1RG_1RD0RB_1LE1RC_0RE1RA_1LE0LF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LG_1LD0LB_1RE1LC_0LE1LA_1RE0RF_1RF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C F F [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1206_10 : ~halts (TM_from_str "1RB1LF_1LC0LD_0RE0LD_0LB1RC_1RG1RF_0RG---_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_0LE0RD_0RB1LC_1LG1LF_0LG---_0LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1206_11 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD1LB_1RE---_0LF1LE_1RG0LE_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1206_12 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_1RG1RF_1LE0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_1LG1LF_1RE0LB_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1206_13 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1LA_1LE1LD_1RF0LD_1LC0RG_0RF1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1206_14 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RC_0LE1LG_0LA1LE_0LE0LF_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1206_15 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RC_0RE0RG_1LF0RE_0LF0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1LD0LC_0LE0LG_1RF0LE_0RF0RA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_1206_16 : ~halts (TM_from_str "1RB1LF_1RC0LF_1LD0RG_1LG0LE_---1LF_1LD0LB_0LA0RG") c0.
Proof. solve_becpos7_vm 1000%N 0%nat F G (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1206_17 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LC1LD_1RA1LE_1RB1LE_0LA0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1206_18 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RE_0LE1RD_1LA0RC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1206_19 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD0RD_0LE0RC_0LB0LA_---0LG_1LB0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1206_20 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD0LD_1RE1LC_1RB0RE_0LG0LA_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1206_21 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0LC0LE_1LA0LF_---1LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1206_22 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_1LE0LG_0LF---_0RF0LC_1LA0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1206_23 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_1RE0LG_1RA1RF_1RE---_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1206_24 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RF1RD_1LE---_1RA0LF_0LG1LD_1LA0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
