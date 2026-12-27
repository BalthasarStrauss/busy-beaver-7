(* BEC7_1952.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1952) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1952_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD---_0LE1LA_1RD1LF_1RD0LG_0LF0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1952_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LE_1LG1LE_0LC0RF_0RA0LB_1RA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1952_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RB_1RA0LE_1LF0RC_1LD0LG_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1952_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF1LE_0LA1LB_1LF0LG_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1952_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG0RE_1RC1LF_1LE---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1952_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG1LE_0LA1LF_0LA---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1952_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG1LE_1LB1LF_1LB---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1952_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RE_1RA1LE_0RF1RC_1LC1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1952_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RE_1LD0LA_1LE1LF_1LG0RC_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1952_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RF_1LA1LE_1RD0LC_0LE0RG_1RC---") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1952_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD0RG_1RE---_1RF1LE_0RG0LA_1LG0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1952_11 : ~halts (TM_from_str "1RB1LA_1RC0RC_0RD1RG_0RE---_1LF1RE_0LG0LF_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LC_0LD1LG_0LE---_1RF1LE_0RG0RF_0RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1952_12 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA0RC_0LG1LE_1LF0RF_1LB0LD_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1952_13 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD---_0RE0RG_1LF1RE_0LA0LF_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1LD---_0LE0LG_1RF1LE_0RA0RF_0RC0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1952_14 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LG1LA_0RB1RE_1RB0LF_1LE1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1952_15 : ~halts (TM_from_str "1RB1LB_1RC0LB_0RD1RC_1LE0RF_1LB1RA_1RG0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_0LD1LC_1RE0LF_1RB1LA_1LG0RF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1952_16 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_1LE1LG_1RF1LG_1RC1LF_---0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1952_17 : ~halts (TM_from_str "1RB1LB_1RC1RF_1LD1RC_1LE0LD_1RA0RG_---1RG_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LF_1RD1LC_1RE0RD_1LA0LG_---1LG_0LE0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1952_18 : ~halts (TM_from_str "1RB1LC_0LA1RB_1LA0RD_1RE1RC_1RF---_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LB_1RA0LD_1LE1LC_1LF---_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1952_19 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LA1RD_1LB---_1RF1LE_0RG0RF_0LD0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1952_20 : ~halts (TM_from_str "1RB1LC_1LA0LE_0LD1LG_0RB1LD_1RF1LE_1RB0RF_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1952_21 : ~halts (TM_from_str "1RB1LC_1LA0LF_0LD---_1RE1LD_1LB1RB_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1952_22 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD0LG_1RE1LD_0RE1RB_1RE0LF_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1952_23 : ~halts (TM_from_str "1RB1LC_1LA1RB_0RD0RE_---1LB_1RF1RC_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_0LD0LE_---1RB_1LF1LC_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1952_24 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0RD_1RE1RC_1LF---_1LG0RF_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RA0LD_1LE1LC_1RF---_1RG0LF_0RG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
