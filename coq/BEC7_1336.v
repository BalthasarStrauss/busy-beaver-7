(* BEC7_1336.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1336) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1336_00 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LD0LC_1RE1LG_0RG1RF_0RA---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_1RD0RC_1LE1RG_0LG1LF_0LA---_0LC0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1336_01 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RC_0LA1LD_1RF1LF_1RC0LG_1LE0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=10 d1=11 *)
Lemma bec7_1336_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RG_1LE1RF_0LA1LA_1RD0RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LG_1RE1LF_0RA1RA_1LD0LD_1RE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F A A [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1336_03 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0LC_1LA0LB_1LC1RF_1RE---_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0RC_1RA0RB_1RC1LF_1LE---_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1336_04 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA0RE_0LF0LG_1LA0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1336_05 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA0RE_1RF0LB_0LG---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1336_06 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1RC_1LA0RC_0LF0RE_1LD0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1LC_1RA0LC_0RF0LE_1RD0RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1336_07 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF1LD_1RC1LE_1LC---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1336_08 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RB_1RE0RG_0RF0RG_1LF0LA_1RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD1LB_1LE0LG_0LF0LG_1RF0RA_1LD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1336_09 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1RF_1LE---_0LA1LC_0LG1RF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1336_10 : ~halts (TM_from_str "1RB0LF_1LB0LC_0RD1LC_0LE1RA_1LF---_1RG1LE_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0111 *)
Lemma bec7_1336_11 : ~halts (TM_from_str "1RB0LF_1LC0LD_1LE1LD_0LB0RG_0LF0RC_1RG---_0RA0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [0;1;1;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1336_12 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LA1LD_0LE1LF_1RF---_1LA1LF_0RB1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1336_13 : ~halts (TM_from_str "1RB0LF_1LC1LA_---1LD_0LE0RD_1RF1LB_1RD1LG_1LF1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1336_14 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD1RC_0RB0LD_---0RF_1RA0RG_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1RD1LC_0LB0RD_---0LF_1LA0LG_0RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1336_15 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0LE_1RF1LC_0LB0LE_0LA0RG_1RF0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1336_16 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1RG_1LE0RC_0RC0LF_0LA1LD_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1LD1LG_1RE0LC_0LC0RF_0RA1RD_1LD1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1336_17 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD0LB_1RE1RA_1LA0RB_0LG1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD0RB_1LE1LA_1RA0LB_0RG1RE_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1000 *)
Lemma bec7_1336_18 : ~halts (TM_from_str "1RB0LF_1RC1RE_0LD0RB_1LA1LD_0LC1RB_1LC0LG_---0RE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [1;0;1;0] [1;0;0;0] [1;0;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1336_19 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RD1LC_0RE0RD_1LF1RE_0LA0LB_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1336_20 : ~halts (TM_from_str "1RB0LG_0LC1LE_1RE1LD_0LC1LA_1RF1LB_1LB0RF_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1336_21 : ~halts (TM_from_str "1RB0LG_0RC0RB_0LD1LF_1LE---_0LA1LD_1RB1LF_0LF1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1336_22 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0LF_0LE1LA_1RC1LE_1RB1LF_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1336_23 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0LG_1LE---_1LF1RE_0LG0LF_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LB_1LD0RG_1RE---_1RF1LE_0RG0RF_1LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1336_24 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA1LF_0RE1RA_0LF0RD_1LG---_1LA1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
