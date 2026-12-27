(* BEC7_1232.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1232) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1232_00 : ~halts (TM_from_str "1RB0LC_1RC---_0LD1LF_1LE1LA_0RF0LD_1RG1LF_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1232_01 : ~halts (TM_from_str "1RB0LD_0LC1RA_1LD1LC_1LE1LA_0LF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1232_02 : ~halts (TM_from_str "1RB0LD_1LC0LB_1LE1RA_1RC0RD_1RG1LF_0LB---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1232_03 : ~halts (TM_from_str "1RB0LD_1LC1LE_1LD1RC_1LA0LD_1RA0RF_1RE1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_1RD1LC_1RA0RD_1LA0LF_1LE1LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1232_04 : ~halts (TM_from_str "1RB0LD_1LC1RG_1LD0LC_1RE1LA_1RF0RE_---0RG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LG_1RD0RC_1LE1RA_1LF0LE_---0LG_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=10 *)
Lemma bec7_1232_05 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA---_0RF1RA_0LB1LE_0RG0RF_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA---_0LF1LA_0RB1RE_0LG0LF_0LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E D [0;0] [0;1] [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_1232_06 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RG_0LE1LD_0LF0LB_1LB0RA_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F G C [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1232_07 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RF_0LA1RE_1LE1LC_1RC1RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LF_0RA1LE_1RE1RC_1LC1LG_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1232_08 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_0LF1RF_0RG0RD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_0RF1LF_0LG0LD_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1232_09 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD0LF_1LA1LB_---1LD_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1232_10 : ~halts (TM_from_str "1RB0LD_1RC1RG_0LD---_0LA1LE_1LA0RF_1RE1RF_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_0RD---_0RA1RE_1RA0LF_1LE1LF_1RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1232_11 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LC0LF_1LG1LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1232_12 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1RC1LG_1LA1LE_0RB1RA_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1232_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD---_1LA1RF_1LD0LE_1RD0LB_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD---_1RA1LF_1RD0RE_1LD0RB_0LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1232_14 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_1LE0RA_1RB0LA_---1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LF_1RE0LA_1LB0RA_---1LG_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1232_15 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA1LD_1LE0LG_1LA1LC_0RB1RA_0LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1232_16 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RD0LC_1RE0RF_0LA0RB_1RG---_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_0LD0RC_1LE0LF_0RA0LB_1LG---_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1232_17 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LC1RD_0RB0LE_1LA1LF_1LA0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E D B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1232_18 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD0LG_1LC1LE_1LA1LC_0RB1RA_0LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1232_19 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0RE_1LE1RF_0LA1LB_0RD0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD0LE_1RE1LF_0RA1RB_0LD0LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1232_20 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0LF_1LA0RC_0LA1LD_0RG1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0RF_1RA0LC_0RA1RD_0LG1LA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1232_21 : ~halts (TM_from_str "1RB0LF_0RC0LC_1RD1LG_1LE0RD_0LB1LF_1LE1LA_0RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1232_22 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA1LC_0LE0RD_1RB1RF_0LG0LC_---1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C D C [1;0] [0;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1232_23 : ~halts (TM_from_str "1RB0LF_1LC---_1RD1LC_0LE0RD_1RC1LA_1RC0LG_1LE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_1232_24 : ~halts (TM_from_str "1RB0LF_1LC0LB_1RF1LD_0LE0LA_0RC0RA_1LG0RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.
