(* BEC7_1305.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1305) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1305_00 : ~halts (TM_from_str "1RB1LD_1LC0RA_1RF1LD_0LE---_1LB1LE_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1305_01 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_---1LE_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1305_02 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LB0LF_1LG0RD_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1305_03 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RF0LE_1LA0LF_0LG0RF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1305_04 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RA0LE_1LF1LG_1LB0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1305_05 : ~halts (TM_from_str "1RB1LE_1LC0LF_1LD1LD_1RA0LE_---1LA_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=10 *)
Lemma bec7_1305_06 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RB_0LA0RC_1RG0LF_0RD0LE_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1LD1LB_0RA0LC_1LG0RF_0LD0RE_0LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C E E [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1305_07 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RC_0LA1RB_1LG1RF_0LA1LF_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1305_08 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_1RC0LE_1LA1RE_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1305_09 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LC_0LE0RD_0RA0LA_---0LG_1RB0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1305_10 : ~halts (TM_from_str "1RB1LF_0RC0LF_0LD1RC_1LE0RB_1LB0LB_1LG0LA_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1305_11 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0RA_1LE0LG_0LF1RE_1LA0LD_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1305_12 : ~halts (TM_from_str "1RB1LF_1LC---_0LF1LD_1RE1LD_1RC0RE_0LA0RG_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1305_13 : ~halts (TM_from_str "1RB1LF_1LC---_1RD1LC_1RE0RD_0LF0LG_0LA1LE_---1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1305_14 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE1LD_0LC1LC_1RA1LA_1LC0LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1305_15 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE1LD_1LB1LC_1RA1LA_1LC0LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1305_16 : ~halts (TM_from_str "1RB1LF_1LC1LG_1RD1LC_1RE0RD_0LF1LB_0LA1LE_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_1305_17 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RC0LD_1LA1RD_0RB0RG_1RC0LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1305_18 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RB_---1LE_1RG0LF_1LA0LF_1RD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1305_19 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0RE_1LF1LE_1LG0LA_1LA0RC_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1305_20 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD0RB_0LA0LE_0LF0LB_1LA0LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1305_21 : ~halts (TM_from_str "1RB1LF_1RC1LA_1RD0LG_1LE0RD_0LB1LE_1LE0LC_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1305_22 : ~halts (TM_from_str "1RB1LF_1RC1LF_1RD1LC_1LE0RD_0LB0LA_---0LG_1RD0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1305_23 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LB1LG_1LA0RE_0RD---_0LF0LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LD_1RB1RG_1RA0LE_0LD---_0RF0RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1305_24 : ~halts (TM_from_str "1RB1LG_0LB1LC_0LD0RC_1RE1LF_1RC1LE_---0LG_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
