(* BEC7_411.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 411) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_411_00 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RD_1RF0RF_0LC0RG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0LD_1LF0LF_0RC0LG_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_411_01 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RD1LA_0RB1RE_1RF0RG_1RB1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LD1RA_0LB1LE_1LF0LG_1LB1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_411_02 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LF0LD_1LA1RG_1LC---_0RD0RF_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_0RF0RD_1RA1LG_1RC---_0LD0LF_1LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_411_03 : ~halts (TM_from_str "1RB0LB_1RC0RD_1RD1LG_0LE0RB_0LG1LF_---1LD_1LC1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_411_04 : ~halts (TM_from_str "1RB0LC_0LB1LA_0RD1RG_1RE1RF_---0RF_1LC0RD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB1RA_0LD1LG_1LE1LF_---0LF_1RC0LD_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_411_05 : ~halts (TM_from_str "1RB0LC_0LC---_1LG0LD_1LE1LC_0LF0RE_1RG1LA_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_411_06 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1LD_1LB1LG_0RF1RE_0LA0RE_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat C E F [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_411_07 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RE0RB_0RB1RG_1LF0RE_0LF0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_1LE0LB_0LB1LG_1RF0LE_0RF0RA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_411_08 : ~halts (TM_from_str "1RB0LC_1RC1LB_0RD0RC_1LE1RC_0LF---_1LA1LG_0LE0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_411_09 : ~halts (TM_from_str "1RB0LD_0LC0RB_1RA1LA_1RG0LE_0LF1LD_0RD---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_411_10 : ~halts (TM_from_str "1RB0LD_1LC1LD_---1LA_1LE1LD_1RF0LE_0RF0RG_1LC1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_411_11 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LD1LC_0LE1LG_1RF0LE_0RF1LA_---1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_411_12 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LG1LA_0LE1LD_1RF1LE_0RB0RF_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_411_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_0LA0LG_0RF0LE_0LF1LE_1RA1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_411_14 : ~halts (TM_from_str "1RB0LD_1RC1LB_0RD0RC_0LE1RG_1LF1LB_0LA1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_411_15 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RG_0LF1LC_1LB0RA_1LB---_1RB0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_411_16 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD1LD_1LE0RD_0LB1LE_---1LG_0RC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_411_17 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LG0LF_0RC1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_411_18 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RF1LD_0LE0RA_1LA1LF_1RG---_0RA0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat B G G [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_411_19 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD---_0RE1RG_1LF0RE_0LF1LG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1RD---_0LE1LG_1RF0LE_0RF1RG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_411_20 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RE0LD_0LC1LB_1RA1RF_---0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1LE0RD_0RC1RB_1LA1LF_---0LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_411_21 : ~halts (TM_from_str "1RB0LE_1LC1LF_1RD1RC_1LA0RC_0LA1LD_---1RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RF_1LD1LC_1RA0LC_0RA1RD_---1LG_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_411_22 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1LE_1RF1LA_1RF0LC_1RG1LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_411_23 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1LC0LF_1LG1LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_411_24 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_1RC0LF_---1LG_1RB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.
