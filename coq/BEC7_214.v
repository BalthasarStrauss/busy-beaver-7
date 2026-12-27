(* BEC7_214.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 214) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_214_00 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0RF_0LD1LA_---0LA_0RD1RG_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LF_1LD0LF_0RD1RA_---0RA_0LD1LG_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_214_01 : ~halts (TM_from_str "1RB1LF_0LC---_1RD1LC_1RE0RD_1LA0LC_0LG1RF_0RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_214_02 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RE1LD_1LE0LF_0LF---_1RG0LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_214_03 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_1RC0LE_0LD1RF_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_214_04 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1RD_0RE---_1RF1LE_1LA0LG_1LD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_214_05 : ~halts (TM_from_str "1RB1LF_0LC1RE_---1LD_1LA0LD_0RE0RA_0LB0LG_1LD0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_214_06 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD0RB_0LD0LE_1LE1RA_0LA0LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_214_07 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_0LE1LG_1RC1LE_1RB1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_214_08 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD0LE_1LC---_1RA0LB_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_214_09 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RE0LD_1LB0LD_1RD1RE_1RG0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LE0RD_1RB0RD_1LD1LE_1LG0LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_214_10 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RD1RC_0RE---_1LA0RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0LD1LC_0LE---_1RA0LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_214_11 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RG_1LE1LD_1RF0LF_1LA0LF_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_214_12 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0RG_1RE0LE_1LF1LD_1LA1RD_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_214_13 : ~halts (TM_from_str "1RB1LF_1RC1LA_1RD1LG_1RE0RD_0LB1RD_---1RC_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_214_14 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD0RC_1LB0RG_1LF0RE_0LF0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LE_1LD0LC_1RB0LG_1RF0LE_0RF0RA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_214_15 : ~halts (TM_from_str "1RB1LG_0LB1RC_1RD0RD_0RE1RD_1LF1RE_0LA0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB1LC_1LD0LD_0LE1LD_1RF1LE_0RA0RF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_214_16 : ~halts (TM_from_str "1RB1LG_0RC0LE_1LD0RE_1LB0RG_0LB1RF_1RA---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_1RD0LE_1RB0LG_0RB1LF_1LA---_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E B [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_214_17 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RC_1LE0LE_0LF1LE_1LA---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_214_18 : ~halts (TM_from_str "1RB1LG_0RC0RD_1RD1LC_1LE0RG_1RF0LE_0RF1LA_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_214_19 : ~halts (TM_from_str "1RB1LG_0RC1RC_1LD0RB_0LE1LC_0LA0LF_0RG---_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_214_20 : ~halts (TM_from_str "1RB1LG_1LB1LC_0LD0RC_1RE1LF_1RC1LE_---0LG_1RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_214_21 : ~halts (TM_from_str "1RB1LG_1LB1LC_1LD1LC_1RE0LD_0RE0RF_1LA1RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_214_22 : ~halts (TM_from_str "1RB1LG_1LB1LC_1RD1LC_1RE0RD_0LE1LF_0LG0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_214_23 : ~halts (TM_from_str "1RB1LG_1LB1RC_1RD1LC_1RE0RD_0LF1LB_0LG1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_214_24 : ~halts (TM_from_str "1RB1LG_1LC---_1RD1LC_0LE0RD_1LF0RB_0RE0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
