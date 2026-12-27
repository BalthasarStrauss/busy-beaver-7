(* BEC7_472.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 472) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_472_00 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RE_1RC1RF_0LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_472_01 : ~halts (TM_from_str "1RB0RA_1LC0LF_---1LD_1RE0LE_0RB1LE_1LG1RA_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_472_02 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB---_1RA1LE_0LG0RE_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_472_03 : ~halts (TM_from_str "1RB0RA_1LC0LG_---1LD_0LE---_1RF1LE_1LB1RB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_472_04 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF0RD_0LB1LE_1LD---_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_472_05 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RC1LD_0LE1LF_0RB1LE_0RE---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_472_06 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC0RA_1LB1RF_1RC0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC0LA_1RB1LF_1LC0LG_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_472_07 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LG0LD_1RE---_1LE0LF_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_472_08 : ~halts (TM_from_str "1RB0RA_1LC0RB_1RC1LD_1LE0LG_0LF---_1RA1LF_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_472_09 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RE1LD_1LC0LG_---0LF_1RA1LF_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1000 *)
Lemma bec7_472_10 : ~halts (TM_from_str "1RB0RA_1LC1LD_0LF1LD_0LE1LG_0LC---_1RA1LB_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;0;0;0] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_472_11 : ~halts (TM_from_str "1RB0RA_1LC1LG_0RE0LD_0LC1RF_1LB0RD_1RE---_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_0LE0RD_0RC1LF_1RB0LD_1LE---_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_472_12 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_0LE1LC_1LF1RG_1RA---_0RG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_0RE1RC_1RF1LG_1LA---_0LG1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=10 *)
Lemma bec7_472_13 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE0LG_1LF1LC_0RB---_0LB1LB") c0.
Proof. solve_bec7_vm 1000%N 0%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_472_14 : ~halts (TM_from_str "1RB0RA_1LC1RB_0LF0LD_1LE0LF_1RF---_1LG0RB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_472_15 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF1LD_1RD1LE_1LB0LE_1RA1LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_472_16 : ~halts (TM_from_str "1RB0RA_1RC---_0LD0LE_0RB1LC_0LD1LF_1LG0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_472_17 : ~halts (TM_from_str "1RB0RA_1RC---_0LD0LG_0RC1LE_1RE0LF_1LE1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_472_18 : ~halts (TM_from_str "1RB0RA_1RC---_0LD0RA_1RE1LD_1RG0LF_1LE0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_472_19 : ~halts (TM_from_str "1RB0RA_1RC---_0RD0LA_1RE0LG_1LF1RE_0LG0LF_0RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC---_0LD0RA_1LE0RG_1RF1LE_0RG0RF_0LB1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_472_20 : ~halts (TM_from_str "1RB0RA_1RC0RG_0LD0LE_1LF1LC_1LD---_1RA1LF_0LE1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_472_21 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD---_1RE1LD_1LG1LF_1LE0LF_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_472_22 : ~halts (TM_from_str "1RB0RC_0LC1RE_0RG0LD_1LA1LD_0RF0RE_0LB0RG_0RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_472_23 : ~halts (TM_from_str "1RB0RC_1LA---_1RF1RD_1LE0RG_0LE0LC_1RC1RA_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_1LF1LD_1RE0LG_0RE0RC_1LC1LA_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_472_24 : ~halts (TM_from_str "1RB0RC_1LA1RE_0RB0LD_0LC1LF_0RF0LA_1LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_0LB0RD_0RC1RF_0LF0RA_1RD1RG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.
