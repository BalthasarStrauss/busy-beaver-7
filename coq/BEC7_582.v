(* BEC7_582.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 582) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_582_00 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LF0RD_1LE0LD_0LB0RG_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_582_01 : ~halts (TM_from_str "1RB0RA_1LC0LF_0LD1LC_1RE1LG_1LB1RB_1RA1LF_---1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_582_02 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB---_1RA1LE_0LB1RG_1LG1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_582_03 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RD1LD_0LB1LE_1RA1LE_0LG0RE_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_582_04 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_1LB0LE_1LF0LF_1RA1LE_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_582_05 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE1LD_0LE---_1RC0LF_1RA0RD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_582_06 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE0LB_1LC0LD_1RA1LF_---1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_582_07 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE0LG_0RB1LE_0RD---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_582_08 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE0LG_0RB1LE_1RE---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_582_09 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RD1LD_0LB1LE_---1RF_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_582_10 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LD0LB_1LE0LD_1LF0RG_1RA1LE_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_582_11 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RF1LD_1RC0LE_1LC0LG_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=011 *)
Lemma bec7_582_12 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF0LD_1LE---_0LC0RB_1RE0LB_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LG_1RF0RD_1RE---_0RC0LB_1LE0RB_0LA0LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A D (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_582_13 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RD1LC_1LF1LE_1LD0LE_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_582_14 : ~halts (TM_from_str "1RB0RA_1LC1LD_1LF1LD_0LE0RG_1LC0LD_1RA1LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_582_15 : ~halts (TM_from_str "1RB0RA_1LC1LG_1LF1LD_0LE---_1LC0LD_1RA1LF_0LC0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_582_16 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD1LB_1LE0LG_1LF0LD_1RC1LE_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_582_17 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB1RD_1LG0LE_1LC1LF_1LE0LD_0RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_582_18 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RG1LD_1RE---_1LB1LF_1LE0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_582_19 : ~halts (TM_from_str "1RB0RA_1LC1RE_---0LD_1LE0LF_1RB0LB_1LG0LG_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_582_20 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LA0LD_1LB0LG_1RB0RF_0LC0RC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LE_1RA0RD_1RB0RG_1LB0LF_0RC0LC_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_582_21 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LE0LD_1LB0LC_1RB0RF_0LG0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LE_1RE0RD_1RB0RC_1LB0LF_0RG0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_582_22 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LF0LD_0RE1LE_0LC0LG_1RA1LC_---0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_582_23 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LF0LD_0RE1LE_0LC1RG_1RA1LC_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_582_24 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RF1LD_1LE---_1LB0RB_1RA1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
