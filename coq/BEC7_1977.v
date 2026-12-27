(* BEC7_1977.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1977) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1977_00 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LE1RC_---0LF_1LA1LG_0LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1977_01 : ~halts (TM_from_str "1RB1LE_1RC1LD_0RD0RC_1LA1RD_---0LF_0LG1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1977_02 : ~halts (TM_from_str "1RB1LE_1RC1LE_0RD0LA_1LB0RC_0LB1LF_0RA0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1977_03 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LA0LE_1LG1RB_1LB0LF_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1977_04 : ~halts (TM_from_str "1RB1LF_0RC0RC_1RD0RG_0LD0LE_1LE1RA_0LA0LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1977_05 : ~halts (TM_from_str "1RB1LF_0RC0RF_1RD1LG_0LE0RD_1RC1LA_0LG---_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1977_06 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD0RB_0LD1LA_1RE1RB_0RG1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD0LB_0RD1RA_1LE1LB_0LG1RG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1977_07 : ~halts (TM_from_str "1RB1LF_1LC0LF_1LD1RC_1LE0LD_1RA1RG_---0RE_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RF_1RD1LC_1RE0RD_1LA1LG_---0LE_0LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1977_08 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LC1LD_1RD1RE_0RG1LF_---1RB_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RC1RD_1LD1LE_0LG1RF_---1LB_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1977_09 : ~halts (TM_from_str "1RB1LF_1LC1RB_0LD0LC_0RE1RB_1RD0RF_1RA1RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_0RD0RC_0LE1LB_1LD0LF_1LA1LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1977_10 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RC_0LE1LD_1RF0LA_1RC0LG_1LE0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1977_11 : ~halts (TM_from_str "1RB1LF_1RC1LA_1RD1RE_1LE0RD_0LB1LE_1RC0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1977_12 : ~halts (TM_from_str "1RB1LF_1RC1LF_1LC1RD_1LB0RE_0RD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RF_1RC1LD_1RB0LE_0LD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1977_13 : ~halts (TM_from_str "1RB1LF_1RC1LF_1RD1LC_1LE0RD_0LB0LA_---0LG_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1977_14 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD1LC_1LE0RD_0LB0LA_---0LC_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1977_15 : ~halts (TM_from_str "1RB1LF_1RC1RB_0RD0RG_1LE0RD_0LE1LF_1LA0RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LB_0LD0LG_1RE0LD_0RE1RF_1RA0LG_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1977_16 : ~halts (TM_from_str "1RB1LG_0LC0RE_0LG0LD_1RE---_0RF0RB_1LF0LG_1LA1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1977_17 : ~halts (TM_from_str "1RB1LG_0LC0RF_0LD0RC_0RE1LA_1RC1LE_0LG---_1RE0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1977_18 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RC_1LE0LA_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1977_19 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LC0LD_1LA1LE_---0RF_0RE0LG_1LA0LE") c0.
Proof. solve_bec7_vm 1000%N 2%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1977_20 : ~halts (TM_from_str "1RB1LG_1LC0LE_1LD1RD_0LA1LB_1RF0LE_0RF0RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1977_21 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LF0LD_1LE---_0LF1LE_1RA1LA_1LE0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1977_22 : ~halts (TM_from_str "1RB1LG_1LC0RB_1RD1LC_0LE0RD_1LF0LA_0RB0LC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1977_23 : ~halts (TM_from_str "1RB1LG_1LC1LC_0LG1LD_1RE1LD_1RF0RE_0LB1LC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1977_24 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RE0LD_1LB0LC_---0RF_1RB1RG_1RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1LE0RD_1RB0RC_---0LF_1LB1LG_1LE0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
