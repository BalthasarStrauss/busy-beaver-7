(* BEC7_1675.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1675) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1675_00 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RF0LE_1RF0LG_1RG1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1675_01 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LA0LE_1LF0LG_0RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1675_02 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RF0LE_1LF0LG_1RB1LC_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1675_03 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LD0RC_1RB1RE_1LF0LE_0RA0LG_---1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1675_04 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_---1LE_0RF1LG_---0LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1675_05 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_1LF1LE_1RD0LB_1LG---_1LB1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1675_06 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_---1LC_1LG0RF_0RE0LA_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_---1RC_1RG0LF_0LE0RA_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=0001 *)
Lemma bec7_1675_07 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA1LG_1LC1RE_1LA0RE_0LC1LA_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1675_08 : ~halts (TM_from_str "1RB1LE_0LC0LB_1LD0RB_1RE1LC_1LG0RF_1RD0RF_---0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1675_09 : ~halts (TM_from_str "1RB1LE_0LC0LG_1LD1LB_1RA---_1RF1LE_1RB0RF_0LC0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1675_10 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LD0LC_1RE1LC_0LF0RE_1LA0LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_1675_11 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LB_0RB1LG_1RF0LE_0RF0LD_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=00 d1=11 *)
Lemma bec7_1675_12 : ~halts (TM_from_str "1RB1LE_0LC1RG_0LE1LD_1LC---_0LF0LE_1LA1LF_0RA0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G B [0;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1675_13 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD---_1LA0LD_1LA1LF_1LD1RG_1RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD---_1RA0RD_1RA1RF_1RD1LG_1LF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1675_14 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RC0LD_0LE1LG_1LA0RC_1RA0RF_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1675_15 : ~halts (TM_from_str "1RB1LE_1LC1RA_0RG0LD_0RE0LC_1RF0RB_1RB1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0LG0RD_0LE0RC_1LF0LB_1LB1LD_0RA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1675_16 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RF_1RD0LA_1LF---_0RC0LB_1LB1RG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1675_17 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LC1RD_1LE0RB_1LA0LF_0RG1LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1675_18 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RD_0LA1LB_1RC0LE_0RG1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0LD_0RA1RB_1LC0RE_0LG1LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1675_19 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LA1RC_---0LF_1LA0LG_1RG1LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1675_20 : ~halts (TM_from_str "1RB1LE_1RC1LD_1RD0RC_0LA1LD_1LF1RD_0LG---_0LB0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1675_21 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD1RF_0RA0LE_1LB1LA_0LA0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=011 *)
Lemma bec7_1675_22 : ~halts (TM_from_str "1RB1LF_0LC1LA_1RD1LB_1RE---_1LB0RE_1LB0LG_0LE---") c0.
Proof. solve_bec7_vm 1000%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=00 d1=1 *)
Lemma bec7_1675_23 : ~halts (TM_from_str "1RB1LF_0LC1RD_1RA1LB_0RA0LE_---1LF_1RG0LF_0RG0LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1675_24 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0LD_0RE0LA_0RF1RE_1LG1RC_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RD0RD_0LE0RA_0LF1LE_1RG1LC_1RA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
