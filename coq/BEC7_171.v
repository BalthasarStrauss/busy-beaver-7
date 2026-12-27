(* BEC7_171.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 171) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_171_00 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RF1LD_0LE1LF_0LB0LG_1RA1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_171_01 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RF1LD_0LE1LG_0LB0LE_1RA1LF_---1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_171_02 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1RB_0LF1LB_0LG---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_171_03 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LF1RD_1LE1LG_1LF0LD_1RG1LE_---1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_171_04 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_1LF0LE_0RF0LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_171_05 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LF1LD_1LE---_0LB1RF_1RA1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_171_06 : ~halts (TM_from_str "1RB0RA_0LC1RD_0LD1LC_1RE1LF_1RA1LE_1LG0LB_1LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_171_07 : ~halts (TM_from_str "1RB0RA_0LC1RD_1RA1LD_1LE1LF_0LB---_0LG1LD_1RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_171_08 : ~halts (TM_from_str "1RB0RA_0LC1RF_0LE1LD_0LC0LG_0RF1LC_0LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_171_09 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_1LG1RG_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_171_10 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1LG1LF_1RD1RD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_171_11 : ~halts (TM_from_str "1RB0RA_0RC0LF_1RD0LB_1RE0RG_1LF0RA_0LB1LB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1LD0RB_1LE0LG_1RF0LA_0RB1RB_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_171_12 : ~halts (TM_from_str "1RB0RA_0RC0RG_1RD1LF_1LE1RD_0LF0LE_0RA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LG_1LD1RF_1RE1LD_0RF0RE_0LA0RD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_171_13 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0LB_1LE0LG_1RF1LC_1RA1LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_171_14 : ~halts (TM_from_str "1RB0RA_1LC0LD_0RE1LD_0LB0RG_1LG1LF_1LE---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_171_15 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0LG_0RF1LF_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_171_16 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LD0LD_0RE0LC_1RF1RG_1LD0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1RD0RD_0LE0RC_1LF1LG_1RD0LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_171_17 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RF0RD_1LE1LD_0LB0RG_1RA1LF_0RF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_171_18 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_0RB0LG_1LD1RC_1RA1LF_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_171_19 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RD1LB_---0LE_1RA1LE_1LC0RG_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_171_20 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE0LD_1LB0LE_1LF0LF_1RA1LE_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_171_21 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE1LD_0LB---_0LD1LF_1RA1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_171_22 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF1LD_0LE---_0RB1LE_0LE1RF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_171_23 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RG0LD_1RE1LE_0LF---_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_171_24 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC0LC_1LB0RF_0LC1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC0RC_1RB0LF_0RC1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.
