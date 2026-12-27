(* BEC7_1282.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1282) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=11 *)
Lemma bec7_1282_00 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RD0RD_1LA1LD_1LA0RE_0LG1LC_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1282_01 : ~halts (TM_from_str "1RB0LF_1RC---_0LD0RC_0RB1LE_0LA0LB_0LG1RF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=10 d1=11 *)
Lemma bec7_1282_02 : ~halts (TM_from_str "1RB0LF_1RC0RE_0LD0RG_1LF1RE_1RD0RD_0LA1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_0RD0LG_1RF1LE_1LD0LD_0RA1RA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat E A A [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1282_03 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LA0LB_1LA1LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1282_04 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD---_1LE0RD_0LB1LE_1LE1LG_0RB0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1282_05 : ~halts (TM_from_str "1RB0LG_0LC0RB_1LF0RD_1RE1LD_0RB0RE_0LA1LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1282_06 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LD1LC_1RE0LC_0LA0RF_0RE1RA_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1282_07 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_0LB1LA_1RF---_1LB0RF_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1282_08 : ~halts (TM_from_str "1RB0LG_1LC0LE_---1LD_1LA0RB_1RF1LE_1RB0RF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1282_09 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LA_1LD1LE_1RF0LE_0RF1RB_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1282_10 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD1LC_1RE1LE_---0LF_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1282_11 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LD1RC_1LA0LD_0RF0LC_1RA0RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RD1LC_1RA0RD_0LF0RC_1LA0LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=10 *)
Lemma bec7_1282_12 : ~halts (TM_from_str "1RB0LG_1RC0RB_0LD0LE_1LF1LC_0LD0RA_1LA1LB_0RD---") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1282_13 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1LE0LG_1RF0LG_1RA1LF_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1282_14 : ~halts (TM_from_str "1RB0RA_0LC0LA_---1LD_0LE1LB_1RF0LG_1RA1LF_0LD1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0101 *)
Lemma bec7_1282_15 : ~halts (TM_from_str "1RB0RA_0LC0RB_1LF1RD_1LE---_0LC1LD_1RA1LG_0LF0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1282_16 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RE1LD_0LC1LF_1RA0LG_1LB0LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1282_17 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1RE_0LF1LB_0LG---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1282_18 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RG1RD_1LC0LB_1LF1LB_0LD---_1RA1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1282_19 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LC0LF_0RB0RD_1RB0LG_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1282_20 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_1RC0RG_---1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1282_21 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_1RG1LC_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1282_22 : ~halts (TM_from_str "1RB0RA_0RC---_1LD1RF_0LD1LE_1RC0LE_1LE0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1282_23 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RG_1RC1LE_1LG1LF_0LB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1282_24 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD---_1LE1RG_1LF1LC_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
