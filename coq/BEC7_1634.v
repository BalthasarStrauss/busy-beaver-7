(* BEC7_1634.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1634) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1634_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG1LE_1LF0RD_0LA---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1634_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RG_1RG1LE_0LD0LF_0RE---_0LC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1634_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD0RG_1LE---_1LE0LF_1RG1LE_0LA0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1634_03 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RC_1LA0LD_0LF1RE_1RF0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LC_1RA0RD_0RF1LE_1LF0LG_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1634_04 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD1RG_0LE0LD_1RE0RB_0LG1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD1LG_0RE0RD_1LE0LB_0RG1LA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1634_05 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LB0LE_0LF1LG_1RD---_1LD1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1634_06 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0LE_1LA0RG_1LC1LF_---1LC_0RD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1634_07 : ~halts (TM_from_str "1RB1LA_1RC1RG_0LC1RD_1RE1RC_1LF0RE_0LF0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_0RC1LD_1LE1LC_1RF0LE_0RF0RA_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1634_08 : ~halts (TM_from_str "1RB1LB_0RC1RE_1LC1LD_0RD0LA_0RF1LE_1RD0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1634_09 : ~halts (TM_from_str "1RB1LB_1LA1LC_0LG1LD_0LE---_1RF1LE_0RF0RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1634_10 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD0RC_1RE0LA_1LF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD0LC_1LE0RA_1RF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1634_11 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD0RC_0RE1RG_1LF1RE_0LB0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD0LC_0LE1LG_1RF1LE_0RB0RF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1634_12 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_1RE0LF_0LF1LG_---1LD_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1634_13 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LA1RE_0LB---_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1634_14 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LA1RE_0LB1LF_---1RB_1LB0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RA1LE_0RB1RF_---1LB_1RB0LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1634_15 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RC_0LE1LD_1RB0LA_1LE0LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1634_16 : ~halts (TM_from_str "1RB1LB_1RC1LD_0LA0RC_0RE1LF_---0LF_1LG0LE_1RC1RB") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1634_17 : ~halts (TM_from_str "1RB1LC_0LC1RD_0LC1LA_1RE0RG_0RF---_1LC0RF_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LD_0RC1RA_1LE0LG_0LF---_1RC0LF_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1634_18 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RD_0LF1RD_1LG1LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=0001 *)
Lemma bec7_1634_19 : ~halts (TM_from_str "1RB1LC_0RC1RA_0LD0RB_1LE---_0RE1LF_0LA0LG_0LF0LA") c0.
Proof. solve_bec7_vm 1000%N 3%nat C C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1634_20 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LE_0RB0RD_0LF1LE_1LG---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1634_21 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LE_0RE---_1LF1LE_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1634_22 : ~halts (TM_from_str "1RB1LC_1LB1RA_0LD0LC_1RE0RA_1RF1RG_0RG---_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LA_0RD0RC_1LE0LA_1LF1LG_0LG---_1RD1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=01 *)
Lemma bec7_1634_23 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LC0LD_1RE1RF_1RD0RG_0RB1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_0RC0RD_1LE1LF_1LD0LG_0LB1RA_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1634_24 : ~halts (TM_from_str "1RB1LC_1LC1LF_0LF1LD_0LE---_0RA0RE_1RG0LB_1RE1LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
