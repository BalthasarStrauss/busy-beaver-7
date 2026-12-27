(* BEC7_744.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 744) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_744_00 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD---_1LE0LC_1LF1LC_1RA1LF_0RF0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_744_01 : ~halts (TM_from_str "1RB0RA_0RC1RB_0RD---_1LE0RD_0LE0LF_1RF1RG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_0LD---_1RE0LD_0RE0RF_1LF1LG_1RE0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_744_02 : ~halts (TM_from_str "1RB0RA_0RC1RC_0LD1LE_1LE---_0LF1LC_1RG0LG_1RA1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_744_03 : ~halts (TM_from_str "1RB0RA_1LB0LC_1RD0RE_0RE---_1LG0LF_1LE1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_744_04 : ~halts (TM_from_str "1RB0RA_1LB1RC_0LE1LD_0LF1LC_1LD---_1RG0LG_1RA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_744_05 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_1RF0LG_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_744_06 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_0RE1RF_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_744_07 : ~halts (TM_from_str "1RB0RA_1LC0LF_0LD1LC_1RE1LD_1LB0RG_1RA1LF_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_744_08 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_0RB1LD_1RD---_1LG1RA_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_744_09 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LG1LD_0LE---_0RF0LF_0LB0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_744_10 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RB1LD_0LE---_0RF1LE_1LB0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_744_11 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1RD_0LF1LE_---1LD_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_744_12 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF1LD_1LE0LG_1RB---_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_744_13 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE1LD_1LA---_0LF1LF_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_744_14 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LF1LD_0LE1RB_1LB0LG_1RA1LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_744_15 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD1LC_1LE0LD_1RF0LG_1RA1LF_---0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_744_16 : ~halts (TM_from_str "1RB0RA_1LC0RG_0LD1LC_1LE0LD_1LF1LD_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_744_17 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF1LD_0LE0RC_1LC0LE_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_744_18 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LG1LD_0LE---_1LF0LE_1LC1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_744_19 : ~halts (TM_from_str "1RB0RA_1LC1LD_1LF1LD_0LE0RG_1LC0LD_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_744_20 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RF1LD_0LE0RG_1LC0LD_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_744_21 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LA1LD_1RE1LG_1LC1LF_1LE0LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_744_22 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE0LF_1RA1LC_0LE0LG_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_744_23 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF0LD_0RE1LE_0LC0LG_1RA1LC_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_744_24 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF0LD_1RE0LC_1LD---_1RG1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
