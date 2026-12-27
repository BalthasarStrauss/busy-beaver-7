(* BEC7_879.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 879) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_879_00 : ~halts (TM_from_str "1RB1LF_0RC0LD_0RD---_1LC1RE_1LA0RG_0LB0LF_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RD_0LD---_1RC1LE_1RA0LG_0RB0RF_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_879_01 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD1LC_0LE0RD_0LA1LF_1LG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_879_02 : ~halts (TM_from_str "1RB1LF_0RC1LC_0LD1RE_1RE---_0LA0RE_1LA1LG_0LC0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F E C [1;0] [0;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_879_03 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD1LC_1RB0LF_0LA0RE_0LG0LC_---1RE") c0.
Proof. solve_bec7_vm 1000%N 4%nat C E C [1;0] [0;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_879_04 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE1LD_0RB0RA_1RA1LA_1LC0LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_879_05 : ~halts (TM_from_str "1RB1LF_1LC0RF_1LD0LB_1RE1LG_1RF0RF_0LA0RE_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_879_06 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD1RC_0RB0LD_0LA0RF_1RB0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RD1LC_0LB0RD_0RA0LF_1LB0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_879_07 : ~halts (TM_from_str "1RB1LF_1RC1LD_0LB0RE_0LA1LB_1RG0RC_0LG---_0RC0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat D C G [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_879_08 : ~halts (TM_from_str "1RB1LG_0LC1LD_1LA1RD_1LE0LG_1RF1LE_0RB0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_879_09 : ~halts (TM_from_str "1RB1LG_0LC1LE_1RD1LC_1RE0RD_0LF0RB_0RD1LA_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_879_10 : ~halts (TM_from_str "1RB1LG_0LC1LF_0LA1RD_1RE0RD_0LE1LB_1RD1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_879_11 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0LA_1LE---_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_879_12 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LC0RD_1LD0LE_1RF1LE_1LF0LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_879_13 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LF_0LE0LA_1RC1LE_1RB1LF_1LF---") c0.
Proof. solve_bec7_vm 1000%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=01 *)
Lemma bec7_879_14 : ~halts (TM_from_str "1RB1LG_0RC0RF_0LD1RF_1RE---_0LC0LE_0LA0RF_1LA1LE") c0.
Proof. solve_bec7_vm 1000%N 0%nat G F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_879_15 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1LC0LD_0LF0RE_1LA0LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_879_16 : ~halts (TM_from_str "1RB1LG_1LC0RG_---1RD_1RE1LD_1RF0RE_0LG0LB_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_879_17 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_1RE---_0RF0RF_0RG1RF_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_1LE---_0LF0LF_0LG1LF_1RB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_879_18 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RD_0LB1LE_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_879_19 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RD_0LB1LE_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_879_20 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LE_0LA1LC_1RF0LE_0RF0RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_879_21 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LF_0LA1RE_0LE1LC_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_879_22 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RF_1LA1LE_1RD0LC_0LE0RB_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_879_23 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD1RB_1RE0LE_1LF1LD_0RA1RD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_879_24 : ~halts (TM_from_str "1RB1RA_0LC0RA_1RC1RD_1LE---_1RG0LF_0LE1LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC0LA_1LC1LD_1RE---_1LG0RF_0RE1RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
