(* BEC7_1046.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1046) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1046_00 : ~halts (TM_from_str "1RB0RA_1RC0LC_0LD0RG_1LE1LE_1LG1LF_0LB---_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1046_01 : ~halts (TM_from_str "1RB0RA_1RC0LD_0LB0RF_1LE1LD_1RF0LG_---1RA_0LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1046_02 : ~halts (TM_from_str "1RB0RA_1RC0LG_1LD1RF_1LE1RD_1LB0LE_0RA---_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RG_1RD1LF_1RE1LD_1RB0RE_0LA---_0RB1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1046_03 : ~halts (TM_from_str "1RB0RA_1RC0RA_0LD1LG_1LF0LE_1LD1LC_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1046_04 : ~halts (TM_from_str "1RB0RA_1RC0RC_0RD0LE_1LD0RC_1LF---_0LE0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1046_05 : ~halts (TM_from_str "1RB0RA_1RC1LD_0LD1LE_1LB0LC_0LF1RA_1LG1RD_0RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1046_06 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD0RA_0RD0LE_0LF1LC_1LB0RG_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1046_07 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD0RA_1RB0LE_0LF1LC_1LB0RG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1046_08 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0LE_1RB1LE_1LF1LC_1LG---_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1046_09 : ~halts (TM_from_str "1RB0RB_1LC1RB_0LD0LC_0RE1RB_1RD0RF_1RG---_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_0RD0RC_0LE1LB_1LD0LF_1LG---_0RA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1046_10 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RA_1LE0LD_1RB1LF_1RC0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD1LA_1RE0RD_1LB1RF_1LC0RG_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1046_11 : ~halts (TM_from_str "1RB0RB_1RC1LF_1LD1RB_1LF0LE_1LG0LD_1RF0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_1RD1LB_1RF0RE_1RG0RD_1LF0LA_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=1 *)
Lemma bec7_1046_12 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD1LE_1LC1LB_---0RF_1LG0RF_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LA_1LD1RE_1RC1RB_---0LF_1RG0LF_0RG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1046_13 : ~halts (TM_from_str "1RB0RC_0LC0RB_0RA1LD_0LE---_1LF0LG_1RB1LF_1LE1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1046_14 : ~halts (TM_from_str "1RB0RC_1LB1LC_0LD0RG_0LE1LD_1RF1LE_0RA0RF_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1046_15 : ~halts (TM_from_str "1RB0RC_1LC1RB_0LD0LC_0RE0LB_1RF---_0RA0LG_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LB_0RD0RC_0LE0RB_1LF---_0LA0RG_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1046_16 : ~halts (TM_from_str "1RB0RC_1RC1LE_1LD0RA_---0LE_1LB1RF_0LG0LD_0LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1046_17 : ~halts (TM_from_str "1RB0RD_0LB0LC_1LD0LG_1RE1LD_1RF0RE_1LC1LA_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1046_18 : ~halts (TM_from_str "1RB0RD_0LC0RB_1RA1LC_0LE1LG_1RF---_1LA0LD_1LF0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1046_19 : ~halts (TM_from_str "1RB0RD_0RC0LB_0LD1RE_1LB1RG_1RF---_1LA0RB_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RB_0RD1LE_1RB1LG_1LF---_1RA0LB_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0101 *)
Lemma bec7_1046_20 : ~halts (TM_from_str "1RB0RD_0RC0RA_0LD1RB_0RE0LC_1RF1RA_1LG---_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LA_0RD1LB_0LE0RC_1LF1LA_1RG---_1RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1046_21 : ~halts (TM_from_str "1RB0RD_0RC0RD_1LA1RF_1LE1RD_0LA0LE_0RG1RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LD_1RA1LF_1RE1LD_0RA0RE_0LG1LC_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1046_22 : ~halts (TM_from_str "1RB0RD_0RC0RF_0RD0LC_1LE1LA_1LC1RE_---1RG_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LF_0LD0RC_1RE1RA_1RC1LE_---1LG_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1046_23 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RF_1LE0RG_1RB0LE_0RB1RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LF_1RE0LG_1LB0RE_0LB1LA_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1046_24 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LD---_1LE1RD_1LA0LE_0RG0LA_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LF_1RD---_1RE1LD_1RA0RE_0LG0RA_1RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.
