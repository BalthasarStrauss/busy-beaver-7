(* BEC7_1290.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1290) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1290_00 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD1RF_1LE0RE_1RB0LE_---1RG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD1LF_1RE0LE_1LB0RE_---1LG_0RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1290_01 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LD0LB_1RE0RG_1RF0RF_0LA0RE_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1290_02 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RD1LC_1RE0RD_0LF1LG_0LA1LE_---0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1290_03 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD0LC_0RD0RE_1LA1RE_0LG0LB_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1290_04 : ~halts (TM_from_str "1RB1LF_1LC1RD_1RE0RB_0RC0RD_1LF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1LE0LB_0LC0LD_1RF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1290_05 : ~halts (TM_from_str "1RB1LF_1LC1RD_1RE0RB_0RC0RD_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1LE0LB_0LC0LD_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1290_06 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD1RC_0RB0LD_---0RF_0RG0RA_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RD1LC_0LB0RD_---0LF_0LG0LA_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1290_07 : ~halts (TM_from_str "1RB1LF_1RC1LF_0RD0RG_1LE0RC_1LA1LE_0LB0LF_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1290_08 : ~halts (TM_from_str "1RB1LG_0LB1RC_1LD0RD_1RE1RD_1LF0RE_0LF0LA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB1LC_1RD0LD_1LE1LD_1RF0LE_0RF0RA_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1290_09 : ~halts (TM_from_str "1RB1LG_0LB1RC_1RD0RC_0LE1LF_0LA1LD_1RC1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1290_10 : ~halts (TM_from_str "1RB1LG_0LC1LD_1LA1LC_1LB1RE_---1RF_1RB0RF_0LD0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1290_11 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0LA_1LE---_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1290_12 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RB_1LE0LD_0LF1LC_1LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1290_13 : ~halts (TM_from_str "1RB1LG_1LC---_1RD1LC_0LE0RD_1RD1LF_0RG0LG_0LA0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1290_14 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LC1LD_1RD1RE_0RF0RB_1LA1RF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0RC1RD_1LD1LE_0LF0LB_1RA1LF_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1290_15 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RC1RD_0LG1LE_---1RF_1RB1LF_0LA1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1290_16 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LA1LD_1LE---_1LF0LE_1RG1LE_0LC0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1290_17 : ~halts (TM_from_str "1RB1LG_1LC1LE_1LD1LD_1LA0LG_1RF0LE_0RF0RB_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1290_18 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_0LE1RF_1LC0RB_1RG---_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_0RE1LF_1RC0LB_1LG---_1RE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1290_19 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LA0LD_0LE1LD_1RF1LE_0RB0RF_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=0001 *)
Lemma bec7_1290_20 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1LF_0LE1RE_1RB1LC_0LG1LA_0LD---") c0.
Proof. solve_bec7_vm 1000%N 3%nat G B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1290_21 : ~halts (TM_from_str "1RB1LG_1RC0RC_0RD0RB_1LD0LE_0RF1LE_0LG0LB_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1290_22 : ~halts (TM_from_str "1RB1RA_0RC1LF_0RD---_1LE0RD_0LE0LF_1LG1RG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RF_0LD---_1RE0LD_0RE0RF_1RG1LG_0LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1290_23 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA1LD_0RE0LD_0LA1RF_1RG0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA1RD_0LE0RD_0RA1LF_1LG0RC_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1290_24 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC0LC_1LB0RF_0LC1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC0RC_1RB0LF_0RC1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
