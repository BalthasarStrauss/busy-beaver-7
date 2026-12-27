(* BEC7_1944.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1944) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=00 d1=01 *)
Lemma bec7_1944_00 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA0LD_1LB1LF_0RB---_1LG0LA_1LA1RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat G E B [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1944_01 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LG0LD_0LE1LB_1RF---_0RB1RA_1LA0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1944_02 : ~halts (TM_from_str "1RB0LG_0LC1RG_0RE1RD_1RC---_1LF1RE_0LA0LF_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LG_0LE1LD_1LC---_1RF1LE_0RA0RF_0LC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1944_03 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RF_1RE1RD_1LF0RC_0RD1LA_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD1LF_1LE1LD_1RF0LC_0LD1RA_1RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1944_04 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LC_1RA1LE_1LF1LF_1RC0LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1944_05 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_1LE1LB_1RD---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1944_06 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1LD_1LA1LC_1RF0RE_0LG0RE_0LA0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1944_07 : ~halts (TM_from_str "1RB0LG_1RC0LF_1RD0RD_1RE0RC_0LF0LA_0LB1LF_---0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat F D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1944_08 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD0RF_1RE---_1RF1RE_1LA0RE_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_0LD0LF_1LE---_1LF1LE_1RA0LE_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1944_09 : ~halts (TM_from_str "1RB0LG_1RC0RF_1RD0RD_1LE1RC_1LA0LE_1RE0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1LD0LD_1RE1LC_1RA0RE_1LE0LC_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1944_10 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RB1LE_1LB0LF_1LC0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1944_11 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RF_1LE1LG_1RF0LD_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_1944_12 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1RE1LF_0RD---_1LG1LD_1RC0LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=1 *)
Lemma bec7_1944_13 : ~halts (TM_from_str "1RB0RA_0LC0LD_0RD1LB_0LE0RF_1LF1LG_1RA1LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A B [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1944_14 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF1LD_0LE---_0RB0LC_1LG0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1944_15 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF1LD_0LE1RF_1LC0LG_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1944_16 : ~halts (TM_from_str "1RB0RA_0LC0RD_1RD0LB_1RE0RG_1LF0LE_1RA1LE_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1944_17 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LB0LD_1RE---_1LF0RB_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1944_18 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RD1LD_0LE1LG_0LB1RF_1RA1LF_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1944_19 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LD1LB_0LE0LG_1RA0RB_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1944_20 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LE1LD_0LC0LB_1RA1LE_---0RG_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1944_21 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RB1LD_0LE1LC_0LF---_1RC1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1944_22 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_1LC0LF_1LC0LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1944_23 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_1LC0RG_---0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1944_24 : ~halts (TM_from_str "1RB0RA_0RC0LF_0LD---_1LE0LC_1RG1LF_0LD0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
