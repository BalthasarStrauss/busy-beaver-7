(* BEC7_1485.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1485) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1485_00 : ~halts (TM_from_str "1RB1LF_1LC0RF_0RD0LB_1RB1LE_1LD---_0LA0RG_1RF0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1485_01 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_0LE1RG_0RF0RC_1LB0RB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_0RE1LG_0LF0LC_1RB0LB_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1485_02 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RD1RC_1LE0RD_0LE0LA_---1LA_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_1LD1LC_1RE0LD_0RE0RA_---1RA_0LC0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1485_03 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD0RB_0LE1LD_1LF0LG_1LA1RC_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1485_04 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RG_1LE1LD_1RE0LF_1LA0LF_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1485_05 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0LE_1LA1LE_0LC0RA_1LG---_1LD1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1485_06 : ~halts (TM_from_str "1RB1LF_1RC1RF_0LC1RD_1RE---_1LA0RA_1RG0LA_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LF_0RC1LD_1LE---_1RA0LA_1LG0RA_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1485_07 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD1RB_1LE0RD_0LE0LF_1RB0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD1LB_1RE0LD_0RE0RF_1LB0RA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1485_08 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0LE1LF_1LA---_1RD0LA_1LA1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1485_09 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RF1LD_0LE1LD_1RF0LA_1RB1LC_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1485_10 : ~halts (TM_from_str "1RB1LG_0LC1RD_0LC1LA_1LE0RE_0RF1RE_1LC0RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LD_0RC1RA_1RE0LE_0LF1LE_1RC0LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1485_11 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LE0LD_0LC---_1LA1LE_0RB0RF_0LF0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E F B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1485_12 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LF_0LE1LA_1RC1LE_1RB1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1485_13 : ~halts (TM_from_str "1RB1LG_0RC1LE_0RD1LC_1LA1LF_0RE1RD_1RE0LF_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1485_14 : ~halts (TM_from_str "1RB1LG_1LB0LC_1RD0LC_0RD1RE_1LE1LF_0LA0RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1485_15 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LA0LD_0RE1LC_1RF0RE_---1RB_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1485_16 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LG1RD_1RE1LD_0RF0RE_0LB1LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1485_17 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RB_1RG1LE_1LF1LA_0LG---_1LA0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1485_18 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RC_1RC1LE_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1485_19 : ~halts (TM_from_str "1RB1LG_1RC0RC_1LD0RB_0LF0LE_0LG1LD_1LG---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1485_20 : ~halts (TM_from_str "1RB1RA_0LC0RD_0LF0LD_1LE1LF_0LB---_1RG0LC_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1485_21 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RC_0LD0LE_1LF1RF_0RA0LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD0LC_0RD0RE_1RF1LF_0LA0RE_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1485_22 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RC_0LD0LE_1RF1LE_1RA0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD0LC_0RD0RE_1LF1RE_1LA0LA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1485_23 : ~halts (TM_from_str "1RB1RA_1LC---_0LC0LD_1RE1LD_1RA0RF_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC---_0RC0RD_1LE1RD_1LA0LF_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1485_24 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_1LD1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1LF_1RD1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
