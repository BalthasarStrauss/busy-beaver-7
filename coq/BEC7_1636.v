(* BEC7_1636.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1636) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1636_00 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_0LB0LE_1RG0RB_0RA0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;0;1] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=0 d1=01 *)
Lemma bec7_1636_01 : ~halts (TM_from_str "1RB1LE_0RC1LA_1RD0RF_1LB1RF_0LA0LE_0RC0RG_---1RA") c0.
Proof. solve_bec7_vm 1000%N 0%nat E C D [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1636_02 : ~halts (TM_from_str "1RB1LE_1LC0RF_---1LD_1LE1RD_1LA0LC_0RG0RF_1LG0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=00 d1=01 *)
Lemma bec7_1636_03 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LF0LD_0LE1LG_1LA0RC_1RA0RF_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F B [0;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1636_04 : ~halts (TM_from_str "1RB1LE_1LC1LB_---1LD_0RA0LA_0LF0RA_1RG0LE_0RG1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1636_05 : ~halts (TM_from_str "1RB1LE_1LC1RF_1LD0LC_1RA1LC_---0LF_1RG0RA_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_1RD0RC_1LA1RC_---0RF_1LG0LA_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1636_06 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0RC_0LB0RG_0LF1LF_0LA1LF_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1636_07 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0RC_0LB1RG_0LF1LF_0LA1LE_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1636_08 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RA1LD_1RA1RF_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1636_09 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LF_0LD0LD_0LG0RB_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1636_10 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LA1LG_0LF0RB_0LB---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1636_11 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD1RF_0LE0LB_1LB1LA_0LA0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1636_12 : ~halts (TM_from_str "1RB1LE_1RC1RE_1RD1RF_1LB1LD_1LC0LD_0LG0RF_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1636_13 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RF1LD_0LE1LD_1RA1LA_1LD0LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1636_14 : ~halts (TM_from_str "1RB1LF_0LC0RE_0LF1LD_1RB1LB_1RA0RB_1LA0RG_---0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1636_15 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1RE0LG_0LF1LC_1LA1LE_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_1636_16 : ~halts (TM_from_str "1RB1LF_0RC1RA_0LD0RD_1LE0RG_1RB0LE_1LC1RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LA_0RD0LD_1RE0LG_1LB0RE_1RC1LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1636_17 : ~halts (TM_from_str "1RB1LF_0RC1RD_1RD1RG_1LE1RB_1LF1RE_0LA0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_1LD1LG_1RE1LB_1RF1LE_0RA0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1636_18 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LE1LD_0LB0RF_1RA---_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1636_19 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1LA_0RB1RE_1RB0LG_0LD---_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1636_20 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_0RG1RF_0RB0RA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_0LG1LF_0LB0LA_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_1636_21 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RE0LD_1LB0LD_1RD1RE_1RG0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LE0RD_1RB0RD_1LD1LE_1LG0LF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_1636_22 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RD1LB_1LA0LD_0RE1RF_1LG0RA_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1636_23 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RG_1LF1LE_0LF0LF_1LA0LD_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1636_24 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RB_---0LE_0LG0LF_1LA0LA_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
