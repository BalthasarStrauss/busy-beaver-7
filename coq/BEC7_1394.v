(* BEC7_1394.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1394) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1394_00 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LD1LB_0LE0LD_1RA1LD_---1RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1394_01 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LF1LD_1RE0LD_0LF1RE_1LG1LC_0RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1394_02 : ~halts (TM_from_str "1RB0RA_0LC1RG_1RD1LB_1LE1RA_1LC0LF_1LC1LF_---1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1394_03 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE1LF_1RF1LE_1RC0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1394_04 : ~halts (TM_from_str "1RB0RA_0RC0LF_0LD---_1LE0LC_1LF1LC_1RG0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1394_05 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0LB_1LE0LD_1LF1LC_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1394_06 : ~halts (TM_from_str "1RB0RA_0RC1LG_1RD---_1LE0LB_0LF0RF_1RC0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1394_07 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD0RC_0LE---_1LF0LC_1RA1LE_1RB0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1394_08 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_1LF---_1RA1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1394_09 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB1LF_1RA1LE_0RG---_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1394_10 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB---_1RA1LE_0LB1RG_1LG0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1394_11 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LF0LD_1LE1LG_0RB1LE_1RA1LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_1394_12 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LD0LD_0LE1LF_1RA0RC_1RE---_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1394_13 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE---_1LC0LD_1RA1LF_0RF0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1394_14 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE---_1RC1LF_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1394_15 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF1LD_0LE---_0RB1LE_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1394_16 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LE1LD_1RB0LG_1LE0LF_1RA1LF_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1394_17 : ~halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1LE1RA_1LF1LE_1RD0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1394_18 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE0LD_1LE0LF_1RA1LC_0LE0RG_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1394_19 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LE0LD_1LB0LG_1RA1LE_1RD1RA_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1394_20 : ~halts (TM_from_str "1RB0RA_1LC1RD_1RG1LD_1RE0LA_---1LF_1LB0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1394_21 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LD1LB_1LE1LD_1RF1RG_---1RA_0RC0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1394_22 : ~halts (TM_from_str "1RB0RA_1LC1RG_---1LD_0LE1LC_1LF1LG_1RA1LF_1RB0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1394_23 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD1LB_1LE0LD_1LF0LD_1RC1LE_---0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1394_24 : ~halts (TM_from_str "1RB0RA_1RC0LE_0LD0RG_1LB0LE_1LF1LE_1RG0LD_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
