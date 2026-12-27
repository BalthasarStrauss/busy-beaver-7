(* BEC7_1152.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1152) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1152_00 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD0LB_1RE1RG_1LA0RB_0LA1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD0RB_1LE1LG_1RA0LB_0RA1RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1152_01 : ~halts (TM_from_str "1RB0LF_1RC1RD_1RD1LC_0LE0RD_0RC1LA_1LC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1152_02 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LE1LD_1LC0LA_0RB1RA_1RB0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1152_03 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE1LA_0RB1LA_0LF---_1RB0LC_1LA1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1152_04 : ~halts (TM_from_str "1RB0LG_1LC0RF_---1LD_0LE1LD_1RF0LG_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1152_05 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA1LD_0LE1LB_1LF---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1152_06 : ~halts (TM_from_str "1RB0LG_1RC0LB_0LD0RC_0RE1LE_1RF1LA_1RC1LF_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1152_07 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE1RD_0RF1LF_0LA0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1152_08 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RF_1LE0LG_1LF0LG_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_1152_09 : ~halts (TM_from_str "1RB0RA_0LB1LC_1LD1RA_1RE---_1LG1LF_1LE0LF_0RC0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1152_10 : ~halts (TM_from_str "1RB0RA_0LB1RC_1RD---_1RE1LF_0LD0RA_1LD0LG_1LF0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1152_11 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LF0RD_0RD0LG_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1152_12 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF1LD_0LE---_1LF0LE_1RG0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1152_13 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RC1LD_0LE1LF_1LC0LG_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1152_14 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RD0LC_1LE---_1LG0LF_1LE0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1152_15 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RE0LD_0RB1LE_1RA0LF_1LC1LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1152_16 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1LB_0LF---_1RE0LG_1RA1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1152_17 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1LB_0LF1RD_0LG---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1152_18 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1RB_0LF---_1RE0LG_1RA1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1152_19 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RG1LD_1LE1LB_0LF1RC_0LG---_1RA1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1152_20 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RF1LD_0LE---_0LC0LD_1LG0RF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_1152_21 : ~halts (TM_from_str "1RB0RA_0LC1LG_1LF1LD_1LE1LC_0LF---_1RG0LF_0LD1RA") c0.
Proof. solve_bec7_vm 1000%N 0%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1152_22 : ~halts (TM_from_str "1RB0RA_0LC1RA_---0LD_1LE1RF_1RB0LB_1LG0LF_1RA1LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1152_23 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LB0LF_1LA---_1LG0LG_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1152_24 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LC0LF_0RB1RF_1LD0LG_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.
