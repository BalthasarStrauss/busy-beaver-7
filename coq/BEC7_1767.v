(* BEC7_1767.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1767) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1767_00 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RE_1LG1RA_1LF0LA_0LC---_1RB1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1767_01 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RG_1LA0LE_1LD0LF_0LD1LA_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1767_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RF_1LD0LE_1LA1LD_1RC1RG_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1767_03 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0RC_0LB0RG_0LF1RF_0LA1LF_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1767_04 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_1RB1RE_1LF0LE_0LG0LA_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1767_05 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD0RC_0LA0LF_1LF1RC_---1RB_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1767_06 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_1LE0LF_1RB---_1RG0LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_1767_07 : ~halts (TM_from_str "1RB1LF_0LC0RG_1RE1RD_1RC---_0LA1LB_1RC0LF_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LG_1LE1LD_1LC---_0RA1RB_1LC0RF_0LD1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C F F [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=11 *)
Lemma bec7_1767_08 : ~halts (TM_from_str "1RB1LF_0LC1RG_0LD0RC_1RE---_1LA1LE_0LE0LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E G B [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1767_09 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RC_0LE0LD_1RF0RC_1RA0RG_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RD1LC_0RE0RD_1LF0LC_1LA0LG_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1767_10 : ~halts (TM_from_str "1RB1LF_0RC1RG_1RD0LC_1RE0RE_0LA0RD_1LB1LA_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1767_11 : ~halts (TM_from_str "1RB1LF_1LC0LA_1LD0LB_1RE0RE_1RB0RD_0LG1LA_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1767_12 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LC0LD_1LA0LF_0RC0RB_1LA0LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1767_13 : ~halts (TM_from_str "1RB1LF_1LC1LC_1RD1LC_1RE0RD_0LF1LB_0LA1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1767_14 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_1LB1RF_1RG0RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_1RB1LF_1LG0LB_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1767_15 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RG_1LF1LE_0LF0RD_1LA0LD_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1767_16 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0LE_1LG1LE_0LC0RA_1LA---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1767_17 : ~halts (TM_from_str "1RB1LF_1RC0RC_0LD0RB_1RE1LC_1LF0LG_1LA0LE_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1767_18 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD1RE_1LB0RC_1RD0LG_---0LD_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1767_19 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD0LB_0LE0RC_0LA---_1LE0LG_0LB1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1767_20 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD1RB_1LE1RD_0LF0LE_0RB0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_0LD1LB_1RE1LD_0RF0RE_0LB0RA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1767_21 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0LF_1LE---_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1767_22 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0RE_1RC1LE_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1767_23 : ~halts (TM_from_str "1RB1LG_0RC1RA_0LD0RB_1LE0RE_0LF1LE_1LA---_0LA0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1767_24 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD1LC_1RE0LC_1LA0RF_0RE1RD_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
