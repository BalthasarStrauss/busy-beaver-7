(* BEC7_505.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 505) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_505_00 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RD1RC_1LE0RD_0LE0LF_1RA1LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LD1LC_1RE0LD_0RE0RF_1LA1RF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_505_01 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0RA_1RE1LG_0RF0RA_0LG0LF_1LD0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_505_02 : ~halts (TM_from_str "1RB0RC_0RC0LG_1LD0RA_1LE---_0LA0RF_0LB0LD_1LF1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_505_03 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF0RC_0LG1RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF0LC_0RG1LF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_505_04 : ~halts (TM_from_str "1RB0RC_1LC---_1LD1RC_0LE0LD_0RF1RG_1RE0RA_0RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1RD1LC_0RE0RD_0LF1LG_1LE0LA_0LB0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_505_05 : ~halts (TM_from_str "1RB0RC_1LC0LB_1LD1LA_1RE1LD_1RF0RE_0RG---_0LB1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_505_06 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LF1LD_0LE1LG_1LA1LE_0RB1RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_505_07 : ~halts (TM_from_str "1RB0RC_1LC1LG_---1LD_0RE1LG_0RE0LF_1RA1LF_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_505_08 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RD1RC_1LE1RC_0LF0RG_0RA0LE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LD1LC_1RE1LC_0RF0LG_0LA0RE_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_505_09 : ~halts (TM_from_str "1RB0RC_1RC1LF_0LD0RA_0LF1LE_---1LC_1LB1RG_0LG0LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_505_10 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RA1LC_0RE1RD_1LF1RE_0LC0LF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LG_1LA1RC_0LE1LD_1RF1LE_0RC0RF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_505_11 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LF1LA_1LE0RG_1LF1RE_0RB0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_1RF1RA_1RE0LG_1RF1LE_0LB0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_505_12 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD1RA_1LE0LC_1LF---_1RC0LG_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD1LA_1RE0RC_1RF---_1LC0RG_0LB0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G D C [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_505_13 : ~halts (TM_from_str "1RB0RD_1RC1LA_1RD1RG_1LE1RA_1LF1RE_1LB0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RA_1LD1LG_1RE1LA_1RF1LE_1RB0RF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_505_14 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_0LE1LF_1RF---_1LG0LF_1LA0LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_505_15 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_0LE1LG_0RF0LD_1LG1LA_1LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_505_16 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LD0RC_0RB1LE_0LG0LF_1LA---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_505_17 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LA0LC_1LC1RD_0RF---_1RD1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LE_1RA0RC_1RC1LD_0LF---_1LD1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_505_18 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LA0LG_1LE1RD_1LA0LE_0RG---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LF_1RA0RG_1RE1LD_1RA0RE_0LG---_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_505_19 : ~halts (TM_from_str "1RB0RE_0LB0LC_1RD1LC_1RA0RB_1RF1RE_0RG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB0RC_1LD1RC_1LA0LB_1LF1LE_0LG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_505_20 : ~halts (TM_from_str "1RB0RE_0LB1LC_1LD1LF_1RA0LC_0RA1RD_1LD1LG_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_505_21 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LA1LC_1LC0RD_1LC0LF_1LG0LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=00 d1=11 *)
Lemma bec7_505_22 : ~halts (TM_from_str "1RB0RE_0LC1RE_---0LD_1LA1LC_0RA1LF_1LG1RA_0LG0LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E B [0;0] [1;0] [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_505_23 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RG_1RD0RF_---1RE_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LG_1LD0LF_---1LE_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_505_24 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RD0LB_1LF1RE_1RD1RG_1LB0LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LD0RB_1RF1LE_1LD1LG_1RB0RF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
