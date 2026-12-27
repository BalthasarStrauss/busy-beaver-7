(* BEC7_695.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 695) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_695_00 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LA_1LE---_0RF1LC_1LF0LG_1LA1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_695_01 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RC_0LE0LF_1RE1LC_0LA1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_695_02 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RC_1LE0LF_1LF0LB_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_695_03 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA1RC_1LE0RD_0LE1LF_1RF1RB_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA1LC_1RE0LD_0RE1RF_1LF1LB_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_695_04 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RB_1LE1LD_0LA0LF_1RA0LD_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=1 *)
Lemma bec7_695_05 : ~halts (TM_from_str "1RB1LG_0RC1RE_0RD---_1LE0RD_0LE1RF_1LA0RB_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LE_0LD---_1RE0LD_0RE1LF_1RA0LB_1RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_695_06 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD0RB_0LE0RA_1LF1LA_---1LC_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_695_07 : ~halts (TM_from_str "1RB1LG_1LC---_1RD1LC_1RE0RD_0LF0RE_0LG1LF_0LA1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_695_08 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LG0LD_1LE---_1RF1LE_1LA0RF_0LE1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_695_09 : ~halts (TM_from_str "1RB1LG_1LC0RE_---0LD_1RA1LD_1RF0RB_1LG1RB_1LA0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G E B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_695_10 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RB0LD_0RE0LC_1RF1RG_0LB1RD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1LB0RD_0LE0RC_1LF1LG_0RB1LD_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_695_11 : ~halts (TM_from_str "1RB1LG_1RC---_1LD1RC_0LE0LD_1RE0RF_1LD1RA_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_1RD1LC_0RE0RD_1LE0LF_1RD1LA_1LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_695_12 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0RC_1RE1RC_1LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_1LD0LC_1LE1LC_1RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_695_13 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0LF_---1LE_1LF1LB_---1RA_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_695_14 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LF_0LA1LE_1LC0RB_1RB1LF_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=01 *)
Lemma bec7_695_15 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RB_---0LE_1LA0LF_1RC1LC_1LA0RE") c0.
Proof. solve_bec7_vm 1000%N 0%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_695_16 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0LE_1RE1RB_1RF0LG_0LC---_1LA1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_695_17 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0RD_0LE1LA_1RA0LF_---1LD_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_695_18 : ~halts (TM_from_str "1RB1LG_1RC1RB_0RD---_1LE1RF_0LF0LE_1RD1RG_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LB_0LD---_1RE1LF_0RF0RE_1LD1LG_1RA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_695_19 : ~halts (TM_from_str "1RB1LG_1RC1RC_1RD0RD_1RE1RD_1LF---_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LC_1LD0LD_1LE1LD_1RF---_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_695_20 : ~halts (TM_from_str "1RB1RA_0RC---_1RD1RC_1LE0RC_1RG0LF_0LE1LF_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1LD1LC_1RE0LC_1LG0RF_0RE1RF_0LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_695_21 : ~halts (TM_from_str "1RB1RA_0RC0RD_1LD---_1LE0RD_0LE0LF_1RG1LF_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LD_1RD---_1RE0LD_0RE0RF_1LG1RF_1RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_695_22 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LD0RG_0LD0LE_1LA1LE_1RA0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LF_1RD0LG_0RD0RE_1RA1RE_1LA0LA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_695_23 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD---_1LE1RG_1LF0LE_0RA1LE_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD---_1RE1LG_1RF0RE_0LA1RE_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_695_24 : ~halts (TM_from_str "1RB1RA_0RC1LA_1LD0RC_0LD0LE_1RF1LE_1LE1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RA_1RD0LC_0RD0RE_1LF1RE_1RE1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
