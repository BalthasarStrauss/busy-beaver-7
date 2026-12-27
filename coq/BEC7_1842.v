(* BEC7_1842.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1842) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1842_00 : ~halts (TM_from_str "1RB1LF_0RC1LC_1RD1LG_0LE0RD_0LA1RE_1RB---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1842_01 : ~halts (TM_from_str "1RB1LF_1LB1RC_1LA0LD_1RE1LD_1RC0RE_0LG1LA_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1842_02 : ~halts (TM_from_str "1RB1LF_1LC---_0LF1LD_1RE1LD_1RC0RE_0LA1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1842_03 : ~halts (TM_from_str "1RB1LF_1LC---_1RD1LC_1RE0RD_0LF1LG_0LA1LE_---1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1842_04 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE1LD_0RB1LC_1RA1LA_1LC0LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1842_05 : ~halts (TM_from_str "1RB1LF_1LC1RC_1RD1LC_1RE0RD_0LF1LB_0LA1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1842_06 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1RC_0RE0LD_1RF0LB_0LE0RG_1RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD1LC_0LE0RD_1LF0RB_0RE0LG_1LA1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1842_07 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1LB_1RE1LD_0LC0RE_1LG0LA_1RA---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1842_08 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RA_1LG1LE_0LF0RD_1LA0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1842_09 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LC1LD_1LG1RE_1LA1RD_1LA0LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1842_10 : ~halts (TM_from_str "1RB1LG_0LC---_1LD0RC_0LE1LD_1RF1LA_1RC0LC_1LD0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1842_11 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RA1LD_1LE0LF_1RC0LA_1LA0LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1842_12 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0LE0RC_1LF1RG_1RB---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1842_13 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LE1RD_0RB0RD_0LG1RF_1RD1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1842_14 : ~halts (TM_from_str "1RB1LG_0LC1LA_1RD1LC_1LB1LE_1RF0LE_0RF0RD_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1842_15 : ~halts (TM_from_str "1RB1LG_0LC1LG_1LD1LB_1LE0LB_0LF---_0RF0RA_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1842_16 : ~halts (TM_from_str "1RB1LG_0RC1RA_1LD0RB_0LD0LE_1RF1LE_1LE0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LA_1RD0LB_0RD0RE_1LF1RE_1RE0LG_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1842_17 : ~halts (TM_from_str "1RB1LG_1LC---_0LG0LD_1RE0RF_1LF1RD_0RA1LG_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0RG0RD_1LE0LF_1RF1LD_0LA1RG_0LE0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1842_18 : ~halts (TM_from_str "1RB1LG_1LC0LE_1RD0LB_1RE1LD_0RF0RE_0LG0RD_0LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1842_19 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LC_1RA0LE_1LF0RE_0RA---_0LA0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1842_20 : ~halts (TM_from_str "1RB1LG_1LC1LD_---1RB_1RE1LD_1RF0RE_0LG1LB_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1842_21 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_1LB1RE_---1RF_0RG0RF_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_1RB1LE_---1LF_0LG0LF_1RB0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1842_22 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LD1RC_1LA0LD_0RF1LD_1RA0RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_1RD1LC_1RA0RD_0LF1RD_1LA0LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1842_23 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LD1LB_1LE0LD_1LA1LE_1RB0RF_---0LD") c0.
Proof. solve_bec7_vm 1000%N 4%nat E F B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1842_24 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LA1LD_1LE1LC_0LB---_0LG0RF_0RA0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C F B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.
