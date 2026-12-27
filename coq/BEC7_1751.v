(* BEC7_1751.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1751) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1751_00 : ~halts (TM_from_str "1RB---_0LB1LC_1RD0LC_0RF0RE_1LA1RA_1RF1RG_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1LD0RC_0LF0LE_1RA1LA_1LF1LG_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1751_01 : ~halts (TM_from_str "1RB---_0LC0LB_1RD1LC_1RG0RE_0RF1RE_1LB1RF_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1LD1RC_1LG0LE_0LF1LE_1RB1LF_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1751_02 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_0LE0LG_1LF0LE_1RB1LE_1LA1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1751_03 : ~halts (TM_from_str "1RB---_0LC0RG_0LD1LB_1LE0LC_1RF0RC_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1751_04 : ~halts (TM_from_str "1RB---_0LC1LE_0LD1LC_1RE1LG_1RF0RG_1LA0RF_1LB1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1751_05 : ~halts (TM_from_str "1RB---_0LC1LF_0RD0RC_1LE1RD_1LA0LF_0LG1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1751_06 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RC_1LE0LE_1LA1LE_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1751_07 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RC_1RE0LE_1LA1LE_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1751_08 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RG_1LE1RD_0LF0LE_0RA1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1LD1LG_1RE1LD_0RF0RE_0LA1RE_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1751_09 : ~halts (TM_from_str "1RB---_0RC1LD_1LA0LD_0LE1LD_1RF1LE_0RG0RF_1LC1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_1751_10 : ~halts (TM_from_str "1RB---_0RC1RA_0LD0RF_1LE1RA_0RF0LE_1LD1RG_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_0RD0LF_1RE1LA_0LF0RE_1RD1LG_1LC0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1751_11 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RC_0LD0LE_1LF0RG_0RF1RE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LC_0RD0RE_1RF0LG_0LF1LE_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1751_12 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RC_0LD0LE_1RF1LD_1RG1RD_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LC_0RD0RE_1LF1RD_1LG1LD_1RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1751_13 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0RB_0LB1RC_1LF1RA_0RE0LG_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1LD0LB_0RB1LC_1RF1LA_0LE0RG_1RF0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1751_14 : ~halts (TM_from_str "1RB---_1LC0LB_1LD1LB_1RE---_1RF0LE_0RF0RG_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1751_15 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LD_0LB1RG_1RF0LE_0RF0RA_0LG0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1751_16 : ~halts (TM_from_str "1RB---_1LC0LD_1LE1LD_0LB0RG_1RF0LE_0RF0RG_1RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=1 *)
Lemma bec7_1751_17 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LD_0LB0LE_0RE1LF_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G A [0;1] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1751_18 : ~halts (TM_from_str "1RB---_1LC0LE_1LB1LD_1LE0LF_1RF0LD_0LA0RG_0RF0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat D G F [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1751_19 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_1LF1RG_0LG1RF_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_1RF1LG_0RG1LF_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_1751_20 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_0RD1RE_0RF1LF_0RG1LA_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_0LD1LE_0LF1RF_0LG1RA_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0101 *)
Lemma bec7_1751_21 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0LD_1LB0RF_0LF0LA_1RF0RG_0RB0RE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat B G (@nil Sym) (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1751_22 : ~halts (TM_from_str "1RB---_1LC0RC_1RA1LD_0RD0LE_1RF1LE_1RB0LG_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1751_23 : ~halts (TM_from_str "1RB---_1LC0RF_0RF1LD_1LE1LG_1RB0LD_0RB1RE_0RC0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1751_24 : ~halts (TM_from_str "1RB---_1LC0RG_0LC1LD_1LE0RC_1RF1LB_0RA1RF_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RC1RD_1RE0LC_1LF1RB_0LA1LF_0LB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
