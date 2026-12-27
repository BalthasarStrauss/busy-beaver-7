(* BEC7_291.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 291) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=11 *)
Lemma bec7_291_00 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RC_1RE1RD_1LF0LA_0RA1LG_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_0LD0LC_1LE1LD_1RF0RA_0LA1RG_0RF0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D G F [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_291_01 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD1LG_1RE0RC_0LA1LB_1LB1LE_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_291_02 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD1RF_0RE1LD_0LF0LC_1RA0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD1LF_0LE1RD_0RF0RC_1LA0LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_291_03 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_1LE1RD_1RD1LA_0LB1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_291_04 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RC_0LE0RC_1RF0LE_1LA1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_291_05 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA0LD_1LB1LF_0RB1LB_1LG---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_291_06 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RA0LD_1LE1LD_0LF1RG_0RB---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F B [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_291_07 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1LE1LA_1RF---_1LB0RF_0LE0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_291_08 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD---_0LE0LF_0LA1LD_1RB1LF_0LF1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_291_09 : ~halts (TM_from_str "1RB0LG_0RC0RD_1RD1LG_1LE---_1RF1LE_0LG0RF_1LA0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_291_10 : ~halts (TM_from_str "1RB0LG_0RC1RC_1LD0RF_1RE---_1LA0LF_0RC1LE_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E C F [1] [0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_291_11 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE1RD_0RB1RD_0RD1LF_---0LA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_291_12 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LD0LC_0RE1RB_1RG1RF_0RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_1RD0RC_0LE1LB_1LG1LF_0LG---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_291_13 : ~halts (TM_from_str "1RB0LG_1RC0LB_0LD0RC_0RA1LE_1LF1LA_1RC1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_291_14 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1LE_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_291_15 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RB1LE_---0LF_1LA0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_291_16 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1LF_1LF1LF_0LA0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_291_17 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LD1LE_1RE1LF_0RF0LA_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_291_18 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0LD_1RE1LF_1LF0RE_0LC1LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_291_19 : ~halts (TM_from_str "1RB0RA_0LC0LD_0RD1RD_0LE0RG_1LF1LB_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_291_20 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LD1LB_1LE1RF_1RD---_1RA1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_291_21 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1LE0LG_1LF0LD_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_291_22 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LD1RD_1LE0LG_1LF0LC_1RA1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_291_23 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RD0LD_1RA0LE_0RF1LF_1RG0LD_1LF---") c0.
Proof. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_291_24 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RB1LD_0LE0RF_0LF---_1RC1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
