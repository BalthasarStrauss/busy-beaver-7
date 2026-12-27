(* BEC7_1453.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1453) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1453_00 : ~halts (TM_from_str "1RB0RA_1LC0RB_1RD1LD_1LE0LF_1RB---_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1453_01 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF0LD_1LE1RE_1LC---_1RA1LC_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1453_02 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RD0LC_1RE0RG_1LF1RC_1RB0LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LD0RC_1LE0LG_1RF1LC_1LB0RB_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1453_03 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RE0LD_1LB0LE_---0LF_1RA1LG_1LF0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1453_04 : ~halts (TM_from_str "1RB0RA_1LC1RB_---1LD_1LE0LE_1RF1LE_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1453_05 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LF1LD_0LE0LG_1LB0LA_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1453_06 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LF0LD_1LE1RB_1LC1LG_1RA1LC_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1453_07 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LD1LB_0LE1LD_1RF1RG_1RA---_1LE0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1453_08 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LF0LD_1LE---_1LB0RB_1LG0LF_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1453_09 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LF1LD_0LE0LF_0LC---_1RA0LC_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1453_10 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LF1LD_1LE0LF_1RD---_1RA0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1453_11 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF1LD_0LE0LB_1LC0LD_1RA1LF_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1453_12 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF1RD_0LE1LD_1LB0LE_1RA1LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1453_13 : ~halts (TM_from_str "1RB0RA_1RC0LE_0LC1LD_1RF1LE_0LB0RG_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1453_14 : ~halts (TM_from_str "1RB0RA_1RC0LE_0LD0RG_1LB0RC_1LF1LE_1RG0LB_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1453_15 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD0LD_1RA1LC_1LG1LF_0LE0RE_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1453_16 : ~halts (TM_from_str "1RB0RA_1RC1LF_0RD0RA_0LE0RD_0LB---_1LG0LC_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1453_17 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0LE_0RF0LE_1LG1LC_1RA1LF_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1453_18 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RD_0RF1LE_1LD0LE_1LA1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD0LD_0LF1RE_1RD0RE_1RA1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1453_19 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD---_0LE0LF_0LF1LD_1LG0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=01 *)
Lemma bec7_1453_20 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD1LE_0LC0RA_1LC0LF_1LE0LD_1RF---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A B [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1453_21 : ~halts (TM_from_str "1RB0RB_0LC0RA_1LG0LD_1RE---_1LF0LE_1RA1LE_1RB0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1453_22 : ~halts (TM_from_str "1RB0RB_0RC1RB_1RD1RG_1LE1RD_0LF0LE_1RA1LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1LD1LG_1RE1LD_0RF0RE_1LA1RF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1453_23 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LD1LC_1RE0LF_0LE1RA_1LG0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1453_24 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD0LC_1RE0RG_0RF---_1RG0RA_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD0RC_1LE0LG_0LF---_1LG0LA_1RB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
