(* BEC7_798.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 798) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_798_00 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_0LE0RD_1LB---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_798_01 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RF1LD_0LE1LA_1LC---_1RG0LG_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_798_02 : ~halts (TM_from_str "1RB0LF_0RC0LG_1RD1LC_1RE1LD_0LA0RE_0LB1LE_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_798_03 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RE_0RE1RG_1RC1RE_0LA1LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LE_0LE1LG_1LC1LE_0RA1RC_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_798_04 : ~halts (TM_from_str "1RB0LF_1LC---_1LE0LD_0LB0LD_1RF1LC_0LA0RG_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_798_05 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RA1LD_0LE0LA_0RA0RE_0LG1RB_0LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_798_06 : ~halts (TM_from_str "1RB0LF_1LC0RG_---1LD_0LE1LD_1LF0LF_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_798_07 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RA1LD_1LE1LE_1LC---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_798_08 : ~halts (TM_from_str "1RB0LF_1RC0RC_0RD1RA_1LE0RC_1LA1LG_1LA1LE_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_798_09 : ~halts (TM_from_str "1RB0LF_1RC0RF_0RD1RB_1LE0LF_1RA---_0RE1LG_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_0LD1LB_1RE0RF_1LA---_0LE1RG_1LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C G G (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_798_10 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RF_1LE0LA_0LF1RD_0RB1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD1LF_1RE0RA_0RF1LD_0LB1RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F E [1] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_798_11 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LA0LB_1LA0LG_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_798_12 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_---0LA_1LG1LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_798_13 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1LG0LA_1LE1LA_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_798_14 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1RE_1LE0LF_---1LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_798_15 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1LA_1RF0LG_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_798_16 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_1LE0RG_1RE0LA_1RD1LA_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_798_17 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_1LE1LB_0LF---_1RE1LG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_798_18 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RC_0LE0RG_0LA1LE_0LB1LB_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_798_19 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD1RC_1LE0RC_1LA---_1LE0LB_0LB1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_798_20 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RE_0LE---_1LA0RG_0LA1LF_1RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0LE_0RE---_1RA0LG_0RA1RF_1LE1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_798_21 : ~halts (TM_from_str "1RB0LG_0LB1LC_1RD1LC_1RE0RD_0LE1LF_0LA0RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_798_22 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RD1LC_0RE0RD_1LF1RE_0LA0LB_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_798_23 : ~halts (TM_from_str "1RB0LG_0RC0LC_1RD1RE_1LE0RD_0LB1LF_1LE0LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_798_24 : ~halts (TM_from_str "1RB0LG_1LC1RF_---1LD_1RE0LB_1LA1LE_1LA0RF_0LE1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
