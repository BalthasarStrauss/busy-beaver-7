(* BEC7_975.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 975) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_975_00 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LA0LD_0RE0RF_0LB0RD_0LB0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_975_01 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD0RC_0LE1RB_1LA1LE_---1LG_0LE0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat E C D [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_975_02 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RG_1RE1LD_---1RF_1LA0LA_1RC1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_975_03 : ~halts (TM_from_str "1RB1LF_1RC1LB_1RD0RC_0LE0RB_1LA0LF_1RG0LE_1RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_975_04 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD---_1LA0RE_1RD1RE_0LG0LF_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD---_1RA0LE_1LD1LE_0RG0RF_0LA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F G [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_975_05 : ~halts (TM_from_str "1RB1LF_1RC1LF_0RD1RE_0RE---_1LB0RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RF_0LD1LE_0LE---_1RB0LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_975_06 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RD1LC_0LE1LD_1RF0LA_1RB1RD_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_975_07 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0LE1LD_1RF0LA_1RB1LC_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_975_08 : ~halts (TM_from_str "1RB1LG_0LC1LA_1RD1LC_1LB1LE_1RF0LE_0RF0RD_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_975_09 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RB_1RE0LD_0LF1LC_1LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_975_10 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LE_0LC0LG_1RA0LF_---1LA_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_975_11 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA1RC_1LE0RD_0LE1LF_1RG1RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA1LC_1RE0LD_0RE1RF_1LG1LA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_975_12 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD---_0LE1RF_1LA1LE_1RD0RF_0LC0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_975_13 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD0RB_1LE1LA_1LF1LE_1RC0LE_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_975_14 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RD1LB_0LE0RD_1RC1RA_1LA1LB_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_975_15 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LA_1LD1LE_1RF0LE_0RF1RB_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_975_16 : ~halts (TM_from_str "1RB1LG_1LC0RE_---0LD_0LE0LE_1RF0RB_1LG1RB_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_975_17 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RE_0LA1LC_0LF1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_975_18 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD1RA_0LD0LE_---1LF_1LF0LG_1LA1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_975_19 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD1RB_0LE0LF_1RC1LF_1LG1LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_975_20 : ~halts (TM_from_str "1RB1LG_1RC1RA_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LA_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_975_21 : ~halts (TM_from_str "1RB1RA_0RC---_0LD1RC_1RE1RF_0RF0LA_1LG0RF_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_0RD1LC_1LE1LF_0LF0RA_1RG0LF_0RG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_975_22 : ~halts (TM_from_str "1RB1RA_0RC---_0RD0RE_1LE0RD_0LE0LF_1RG1LF_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_0LD0LE_1RE0LD_0RE0RF_1LG1RF_1RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_975_23 : ~halts (TM_from_str "1RB1RA_0RC1RG_1LD0RC_0LD0LE_1RF1LE_1LE0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LG_1RD0LC_0RD0RE_1LF1RE_1RE0LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_975_24 : ~halts (TM_from_str "1RB1RA_1LC---_1LD1RC_0LE0LD_1RE0RF_1LG1RF_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC---_1RD1LC_0RE0RD_1LE0LF_1RG1LF_0RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
