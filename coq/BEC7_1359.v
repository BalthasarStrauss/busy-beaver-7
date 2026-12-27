(* BEC7_1359.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1359) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1359_00 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RG_1LE0LC_1RF1LC_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1359_01 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD---_1LE0LC_1RF1LC_1RA1LF_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1359_02 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD---_1LE0LG_0LF0LD_1RA1LG_1LF0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1359_03 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD---_1RE0RG_1LF0RA_0LG1LB_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_1LD---_1LE0LG_1RF0LA_0RG1RB_1LF0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1359_04 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_0LF---_1RF1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1359_05 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB1RG_1LF0RF_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1359_06 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RF_1RA1LE_0RG---_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1359_07 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RG_---1LF_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1359_08 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB1RF_1RA1LE_0LG---_0RE0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1359_09 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB---_1RA1RG_0LB0RE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1359_10 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE1LD_0LB---_1LF---_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1359_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC---_1LF0RG_1LB1RC_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC---_1RF0LG_1RB1LC_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_1359_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC0LC_1LB0RF_1LB1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC0RC_1RB0LF_1RB1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1359_13 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LD1LA_1LD0LE_1LF1LG_1RA1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1359_14 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LE1LD_1RB1LG_1LE0LF_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1359_15 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LG1LD_0LE0LF_0LF---_1RA1LF_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1359_16 : ~halts (TM_from_str "1RB0RA_1LC0RG_0LE1LD_0LB1LC_1RF0LF_1RA0LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1359_17 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LG1LD_1RE---_1LC1LF_1LE0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1359_18 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LE0LD_1LB0LB_1RA1LE_1RC0LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1359_19 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1RA1LE_0RB0LF_0LE0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1359_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LE0LD_1LC0LF_1LF---_1LG0LG_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1359_21 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB0RD_1LF0LE_1LD1LG_1LC1LD_---0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1359_22 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD1LB_1RB1LE_---0LF_1LG0LF_1LD1LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1359_23 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD1LC_1LG1LE_---0LF_1LD0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1359_24 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LG0LD_1LE1LC_1RA1LD_0LE1RA_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [0;1] [1;1] 5000%N. Qed.
