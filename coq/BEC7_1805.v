(* BEC7_1805.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1805) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1805_00 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RE1LE_1RC0LA_1LG1LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_1805_01 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1LB_1LG0LB_0RB---") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1805_02 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD---_1RE0RC_0LA0LF_1LF1RB_0LB0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1805_03 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LC0RD_1LA0RE_1RD1RE_0LA1LF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_1RC0LD_1RA0LE_1LD1LE_0RA1RF_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1805_04 : ~halts (TM_from_str "1RB0LG_0LB1RC_1RD1RA_0LE---_1RF1RE_1LA0RE_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB1LC_1LD1LA_0RE---_1LF1LE_1RA0LE_0RA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1805_05 : ~halts (TM_from_str "1RB0LG_0LC---_1LF0LD_1RE1LD_0RC0RE_1LA1LG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=10 *)
Lemma bec7_1805_06 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LD1LB_0RE1LB_0LA1RF_0RB1RE_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F [0;1] [0;0] [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1805_07 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LG0LD_1LE1LB_0LF---_0RB1RA_1LA0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat G F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1805_08 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LG0LD_1LE1LB_1RD---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1805_09 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_0LE1LA_1RF1LD_1LB0RF_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1805_10 : ~halts (TM_from_str "1RB0LG_0RC0RD_1RD0RF_1RE---_1RF0RC_1LA1RE_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1LD0LF_1LE---_1LF0LC_1RA1LE_1RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1805_11 : ~halts (TM_from_str "1RB0LG_0RC1LC_1RD1LF_0LE0RD_0LA1LA_1LC0LF_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1805_12 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA0RF_1RE1RG_1RF---_1RC1RF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LD_1RA0LF_1LE1LG_1LF---_1LC1LF_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1805_13 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RE0LD_1LB1RF_1LG0RD_1RE---_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LE0RD_1RB1LF_1RG0LD_1LE---_0RD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1805_14 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LE0LD_0LC1LB_0RF---_1RF1RA_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1RE0RD_0RC1RB_0LF---_1LF1LA_0LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1805_15 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RF0RB_1RE1LA_0RB---_1LG1RC_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1LF0LB_1LE1RA_0LB---_1RG1LC_0RC0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1805_16 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LA1LD_1LA1LB_0RB0RF_---1RA_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1805_17 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_1LB1LB_0RF---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1805_18 : ~halts (TM_from_str "1RB0LG_1RC0LB_0LD0RC_0RA1LE_1RF1LA_1RC1LF_0RA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1805_19 : ~halts (TM_from_str "1RB0LG_1RC0LE_1LD---_1RF0RE_0LB1RD_1LG0RA_0RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RE_1RD---_1LF0LE_0RB1LD_1RG0LA_0LF1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1805_20 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1LE0LD_1LF0LD_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_1805_21 : ~halts (TM_from_str "1RB0RA_0LC---_1RD0RC_0LE0LF_1LG1LF_0LD0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A B [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1805_22 : ~halts (TM_from_str "1RB0RA_0LC---_1RE0LD_0RC1LF_1RA1LE_1LC0LG_0LF0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1805_23 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LE1LD_0RE0LB_1RF1LB_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1805_24 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LE1LD_0LE---_1LF0LC_1LG0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
