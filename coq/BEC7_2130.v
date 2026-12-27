(* BEC7_2130.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2130) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2130_00 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RD1RE_0RF0LE_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LD1LE_0LF0RE_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2130_01 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE0LC_0RF1RE_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE0RC_0LF1LE_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2130_02 : ~halts (TM_from_str "1RB---_1LC1RG_0LC1LD_1RD1RE_0RG1LF_1LC0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0RC1RD_1LD1LE_0LG1RF_1RC0LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2130_03 : ~halts (TM_from_str "1RB---_1LC1RG_0RE0LD_1LC0LD_0RF1RE_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0LE0RD_1RC0RD_0LF1LE_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_2130_04 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RG_1LB1LE_1LB1LF_0LB---_0RC1RB") c0.
Proof. solve_bec7_vm 1000%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2130_05 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1LB_1RE1LD_0LC0RE_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_2130_06 : ~halts (TM_from_str "1RB---_1RC0RB_0LC1LD_0LE0RD_1LF0LG_1RB1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2130_07 : ~halts (TM_from_str "1RB---_1RC0RB_0LC1LD_0LE1RB_1LG0LF_1LE---_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2130_08 : ~halts (TM_from_str "1RB---_1RC0RB_0LC1LD_0LF0RE_1RB1LE_1LE0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2130_09 : ~halts (TM_from_str "1RB---_1RC0RB_0LD0LB_0LE1LD_1RF0LG_1RB1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2130_10 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RC_0LD0LE_1RA1RC_1LE1RF_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LC_0RD0RE_1LA1LC_1RE1LF_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2130_11 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF0LD_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2130_12 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RG_1RE---_1LF0RE_0LF0LB_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1LD0LG_1LE---_1RF0LE_0RF0RB_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=001 *)
Lemma bec7_2130_13 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RF_0LE1LB_0LB---_1RG0RF_0LG1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2130_14 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LD_1LE0RD_0LB1LE_---1LG_1LE0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2130_15 : ~halts (TM_from_str "1RB---_1RC1LG_0LD0RC_0RB1LE_0LF0LB_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2130_16 : ~halts (TM_from_str "1RB---_1RC1RG_0RD0LC_1LE1RF_1LC1RE_---0RG_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_0LD0RC_1RE1LF_1RC1LE_---0LG_1RE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2130_17 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LF1LC_1RC1RA_---0LD_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RF1RC_1LC1LA_---0RD_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2130_18 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0RD_1LA1RD_1LF1RE_0LA0LF_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1LD0LD_1RA1LD_1RF1LE_0RA0RF_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2130_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1RB1LF_0LE---_------") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2130_20 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RC0LE_1LA0LF_---1LE_------") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=001 *)
Lemma bec7_2130_21 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RC1RD_0LD1LE_0LF1LA_0LA---_------") c0.
Proof. solve_bec7_vm 1000%N 2%nat F B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2130_22 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RA1RF_1RA0RC_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LA1LF_1LA0LC_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2130_23 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_1LC---_1LF0RE_0LF0LA_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_1RC---_1RF0LE_0RF0RA_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2130_24 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1RC_0RB0LD_---0RF_1LC0RA_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1LC_0LB0RD_---0LF_1RC0LA_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
