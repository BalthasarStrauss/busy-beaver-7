(* BEC7_984.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 984) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_984_00 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_0RF1LF_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_984_01 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RF_1RA1LE_0RG---_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_984_02 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LD1RD_1LG1LE_---1LF_0LB0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_984_03 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LG0LD_1LE0RB_0RB1LE_1RA1LF_0LF---") c0.
Proof. solve_bec7_vm 1000%N 2%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_984_04 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE0RB_1RC1LF_---1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_984_05 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC0RF_1LB0RD_1LG---_1RG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC0LF_1RB0LD_1RG---_1LG1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_984_06 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LC1LD_1RE0LA_0RG0RF_0LA0RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LB_0RC1RD_1LE0RA_0LG0LF_0RA0LD_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_984_07 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LG1LD_1RC1LE_0LF---_1RA1LF_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_984_08 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF0LD_1RE0LC_1LD---_1RG1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_984_09 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LE0LD_1LB0LG_1RA1LE_1RD0RE_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_984_10 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LG0LD_0LE1LB_0LF---_1RA1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_984_11 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD1LB_1LE0LD_1LF1LE_1RB0LG_---0RB") c0.
Proof. solve_bec7_vm 500%N 4%nat E A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_984_12 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE0LD_1LE1LG_1RA1LC_0LC0RA_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_984_13 : ~halts (TM_from_str "1RB0RA_1RC0RC_0LD0LG_1RA1LE_1LD1LF_0LC0LF_---1LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_984_14 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0RA_0LG0LE_---1LF_1LD0LD_1LB0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_984_15 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0RA_0LG0LE_0LG1LF_1LD---_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_984_16 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0RA_1LG0LE_1LG1LF_0LC---_1LB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_984_17 : ~halts (TM_from_str "1RB0RB_0LC0RA_0LD0RB_1RE0LC_1LF1RA_---1LG_1LD1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G A B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_984_18 : ~halts (TM_from_str "1RB0RB_0RC1RB_1RD1RG_1LE1RD_0LF0LE_1RA1LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1LD1LG_1RE1LD_0RF0RE_1LA1RF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_984_19 : ~halts (TM_from_str "1RB0RB_1LC0RA_0RE0LD_0LC---_1LF0RG_1LB1RC_0RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_0LE0RD_0RC---_1RF0LG_1RB1LC_0LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_984_20 : ~halts (TM_from_str "1RB0RB_1RC0LG_1LD0RC_0LE1LD_1RB1RF_0LB---_1LF0LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_984_21 : ~halts (TM_from_str "1RB0RB_1RC1LG_1LD1RC_0LE0LD_1RE0RF_1LD1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RG_1RD1LC_0RE0RD_1LE0LF_1RD1LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_984_22 : ~halts (TM_from_str "1RB0RC_0LA---_0RD1RC_1LE1RD_0LF0LE_1RG1LF_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0LD1LC_1RE1LD_0RF0RE_1LG1RF_0RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_984_23 : ~halts (TM_from_str "1RB0RC_0RC1LA_1LD1RC_0RE0LD_0LC1RF_0RG---_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_1RD1LC_0LE0RD_0RC1LF_0LG---_1RC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_984_24 : ~halts (TM_from_str "1RB0RC_0RC1RB_1LD1LF_1LE0RG_0RC0LE_1RD---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1LB_1RD1RF_1RE0LG_0LC0RE_1LD---_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
