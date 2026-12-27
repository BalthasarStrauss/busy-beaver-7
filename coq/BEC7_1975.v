(* BEC7_1975.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1975) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1975_00 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD---_1LD0LE_1RF1LE_1LG0RF_0RB0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1975_01 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD1RC_1LE1RG_0LA0LE_---0RC_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD1LC_1RE1LG_0RA0RE_---0LC_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1975_02 : ~halts (TM_from_str "1RB1LB_0LC0RC_1RE0RD_1LA1LF_0LD0RE_1LG---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1975_03 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LG1LA_0RB1RE_1RB0LF_1LE1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1975_04 : ~halts (TM_from_str "1RB1LB_1LC1RF_0LD0LC_1RE1LC_0RF---_0LG0RE_0RA0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1975_05 : ~halts (TM_from_str "1RB1LB_1RC---_1LD1RC_1LE0LD_0RF0RA_0RG1RE_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC---_1RD1LC_1RE0RD_0LF0LA_0LG1LE_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1975_06 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RE0LD_1RF---_1RG0LG_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LE0RD_1LF---_1LG0RG_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1975_07 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RF1RE_1LG0RA_1RE---_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LF1LE_1RG0LA_1LE---_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1975_08 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RG1RE_1LF0LF_1RC1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LG1LE_1RF0RF_1LC1LF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1975_09 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA1LD_1RE1LD_0LF0RE_0RC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1975_10 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LA1RE_0LB0LG_1RF1LE_0RC0RF_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1975_11 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD1LF_0LE0RD_1RB0LA_1LC0LG_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=4 qL=- d1=0110 *)
Lemma bec7_1975_12 : ~halts (TM_from_str "1RB1LC_0LA0RD_0LD1LF_1RE1LB_0RB0RE_0LG0LE_0LE---") c0.
Proof. solve_becpos7_vm 1000%N 4%nat C B (@nil Sym) (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1975_13 : ~halts (TM_from_str "1RB1LC_0LA1LG_1LD0RB_1RE0LC_1LA0RF_0RE1RD_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat C F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1975_14 : ~halts (TM_from_str "1RB1LC_0LB0LC_1RD1RG_0RE1RE_1RF1RE_1LA---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB0RC_1LD1LG_0LE1LE_1LF1LE_1RA---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1975_15 : ~halts (TM_from_str "1RB1LC_1LA0LD_0LD1LG_0RE0LE_1RF---_1LC0RF_1LC0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1975_16 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD0RC_0LA1LB_1RF0LG_1RC1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1975_17 : ~halts (TM_from_str "1RB1LC_1LA0LG_0LD---_1RE0LD_0RE0RF_1LB1LC_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1975_18 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LD_1RE1LD_---0LF_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1975_19 : ~halts (TM_from_str "1RB1LC_1LA1LD_0LB---_0LC1LE_1RF1LE_0RG0RF_1LC1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1975_20 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LD_1RE1LD_---1LF_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1975_21 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LE_0RE---_0LF1LE_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1975_22 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0LD_1LE1LD_1RF---_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1975_23 : ~halts (TM_from_str "1RB1LC_1RC0RB_1RD0LF_1LE---_1RG0RF_0LC1RE_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LB_1LD0RF_1RE---_1LG0LF_0RC1LE_1RA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_1975_24 : ~halts (TM_from_str "1RB1LD_0LC0RF_1RE1RD_1RC0LD_0LA1LB_0RG1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1LE1LD_1LC0RD_0RA1RB_0LG1LA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C D D [1] [0] [1;0] [1;1] 5000%N. Qed.
