(* BEC7_1119.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1119) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1119_00 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LG0LD_0RE0RF_0LF0RC_1LB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1119_01 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF1LD_0LE---_0RB1LF_0RF1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_1119_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC---_1LF0RF_1LG1RF_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC---_1RF0LF_1RG1LF_1RC0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1119_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC1LG_1LB1RF_1LE1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC1RG_1RB1LF_1RE1LC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1119_04 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LE1LD_1LA1LE_1LE0LF_1RA1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1119_05 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LG1LD_0LE---_1LF---_1RA1LF_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1119_06 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RD0LC_1LE1RF_1LB0LE_1RA1LF_---1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1119_07 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1LE0LD_1LF1LC_1LG1RF_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_---0RD_1RE0RD_1RF1RC_1RG1LF_1RA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1119_08 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_0LE0LG_1LC0LD_1RA1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=0001 *)
Lemma bec7_1119_09 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG0LD_1LE0LF_1RB---_1LB0LG_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1119_10 : ~halts (TM_from_str "1RB0RA_1LC1RD_---1LD_0LE0LG_1LF---_0RD1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1119_11 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LE1LD_0LB1LC_1RF0LF_1RA1RC_---1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1119_12 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RF1LD_0LE---_1LB0LE_1RA1LF_0LA0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1119_13 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB0RF_1LE1LD_1RF0LG_---1RA_1LG0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1119_14 : ~halts (TM_from_str "1RB0RA_1RC0LD_1RD1LE_0LC0RA_1LC0LF_1LG0LD_1LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1119_15 : ~halts (TM_from_str "1RB0RA_1RC0LE_0LD---_0RD0RE_1LE1LF_0LG0LA_1RD0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1119_16 : ~halts (TM_from_str "1RB0RA_1RC0RG_1RD1RF_1RE---_0LF0LF_1RA1LG_1LF0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1119_17 : ~halts (TM_from_str "1RB0RC_0LA1RF_0LD1RG_1LE0LE_1LA0LD_0RF0RA_---0RC") c0.
Proof. solve_bec7_vm 1000%N 4%nat E F B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1119_18 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RD1LC_1RE0RD_1LF1LA_1RC0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1119_19 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD1RC_1LA0LD_0RF1RG_---1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD1LC_1RA0RD_0LF1LG_---1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1119_20 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0LC_0RE1RD_1LF1RF_1LC1RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_1LD0RC_0LE1LD_1RF1LF_1RC1LG_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1119_21 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF1LF_1LG1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF1RF_1RG1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1119_22 : ~halts (TM_from_str "1RB0RC_1RC1LE_0LD0RA_1LF0LE_1LB0RC_0LG---_0LE0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E A C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1119_23 : ~halts (TM_from_str "1RB0RC_1RC1LF_1LD0RA_1RB0LE_---1LC_1LB0RG_0LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1119_24 : ~halts (TM_from_str "1RB0RC_1RC1RA_0LD0RB_---1LE_1RF0LE_1LG1LC_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LA_0RD0LB_---1RE_1LF0RE_1RG1RC_1RE1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.
