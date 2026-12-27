(* BEC7_394.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 394) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_394_00 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LC---_1LF1LC_1RB1LG_1LD0LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat D A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_394_01 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LC0LF_0RB1RF_1LG0LC_0RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_394_02 : ~halts (TM_from_str "1RB0RA_0RC---_0LD0LE_1LE0LC_1LF0LC_1LG0RF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_394_03 : ~halts (TM_from_str "1RB0RA_0RC---_0LD0RE_1LE0LF_1RC1LC_1LG0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_394_04 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD---_1LE1LB_0RF1RD_1RG1RF_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RB_1RD---_1RE1RB_0LF1LD_1LG1LF_1RD1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_394_05 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD---_1RE0RG_1LF0RA_---1LB_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_1LD---_1LE0LG_1RF0LA_---1RB_0RB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_394_06 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0LE_0RC0LC_1LF---_1LG1LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_394_07 : ~halts (TM_from_str "1RB0RA_1LB1LC_1LD1RC_0LE0LG_1LF0RC_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_394_08 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1RG_1RA---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_394_09 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_0LF---_1RF1RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_394_10 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LD1RD_1RG0LE_---1LF_0LB0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_394_11 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LG0LD_0RD1LE_1LF---_0LB0RG_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_394_12 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LF1LD_0LE1RB_0RB1LE_0RA---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_394_13 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LG0RD_1LE1LD_0LF---_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_394_14 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LD1RB_0LF0LE_1RF---_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_394_15 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE0LD_1RA1LD_0LG0LF_1LG0LD_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_394_16 : ~halts (TM_from_str "1RB0RA_1LC0RG_0LE0LD_1LE---_1LF1LC_1RA1LF_0LD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_394_17 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RD1LC_1LG1LE_---0LF_1LD0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=0 d1=01 *)
Lemma bec7_394_18 : ~halts (TM_from_str "1RB0RA_1LC1LF_0RE0LD_0LC1RC_1LB0RF_1RG1RA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_0LE0RD_0RC1LC_1RB0LF_1LG1LA_---1RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_394_19 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RE0LD_1LB---_1RA1LE_0RG0RE_0LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_394_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD0LC_0RE0RG_1RF---_1RG---_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0RD0RC_0LE0LG_1LF---_1LG---_1RB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_394_21 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD1LB_1LE0LD_1LF1LE_1RB1LG_---0LD") c0.
Proof. solve_bec7_vm 1000%N 4%nat E A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_394_22 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LF0LD_0LE0LD_1RF0RG_0RE1LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0RF0RD_0RE0RD_1LF0LG_0LE1RB_1RB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_394_23 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD1LB_1RC1LE_1LD0LF_1LE0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_394_24 : ~halts (TM_from_str "1RB0RA_1LC1RB_---1LD_1RE0LE_1RF1LE_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
