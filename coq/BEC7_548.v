(* BEC7_548.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 548) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_548_00 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_1LE1LG_1LF1LG_1RC1LF_---0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_548_01 : ~halts (TM_from_str "1RB1LB_1RC1LB_1LD0RG_0LD1LE_---0LF_1RF1RA_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RB_1RD0LG_0RD1RE_---0RF_1LF1LA_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_548_02 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RF_1RE0LG_1RC0RC_1RC0RG_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LF_1LE0RG_1LC0LC_1LC0LG_0RD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D G [1] [0] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_548_03 : ~halts (TM_from_str "1RB1LC_0LB1LA_1RD1RG_1RF1RE_---0RC_0LC1RD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB1RA_1LD1LG_1LF1LE_---0LC_0RC1LD_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_548_04 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RD_1LE0LF_0LG1RF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_548_05 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LF_1RE---_1LF0RB_1RA1LG_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_548_06 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0RC_1LA1LF_1RC1LG_1LG---_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_548_07 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD1LA_0LE---_0LF1LE_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_548_08 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA0RG_0LE0RB_1LF---_1LA1LG_0LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_548_09 : ~halts (TM_from_str "1RB1LC_1LB1RA_1LA0LD_0RE0LC_1RE0RF_1RG1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LA_1RA0RD_0LE0RC_1LE0LF_1LG1RD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_548_10 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LA0LC_1RE0RB_1RF1RB_1RG1LF_---0RC") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_548_11 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1LE_0LA1RD_0LG1LF_1RB1LA_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat C B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_548_12 : ~halts (TM_from_str "1RB1LC_1RC0RG_1RD0RA_1LE1RD_1LF0LE_1RC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LG_1LD0LA_1RE1LD_1RF0RE_1LC0RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_548_13 : ~halts (TM_from_str "1RB1LD_0LC1RE_1RF1RD_1LA0RC_0LE1RB_1LG---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LE_1LF1LD_1RA0LC_0RE1LB_1RG---_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_548_14 : ~halts (TM_from_str "1RB1LD_0RC---_0LD1RE_0LA0LF_1LD0RE_1LG1RA_1LB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_548_15 : ~halts (TM_from_str "1RB1LD_0RC1RB_0LC1RD_1LA0RE_0RF1LB_0RG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_0RC1LD_1RA0LE_0LF1RB_0LG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_548_16 : ~halts (TM_from_str "1RB1LD_1LC0LG_1LA1RC_0LA0RE_1LG1RF_0RE0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RG_1RA1LC_0RA0LE_1RG1LF_0LE0LF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_548_17 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LE1LD_1LA0LG_1RF0RB_1RB0RD_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_548_18 : ~halts (TM_from_str "1RB1LD_1RC---_0LD1RE_0LA1LC_0LE1LF_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_548_19 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0RC_1RE0LA_1LF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0LD0LC_1LE0RA_1RF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_548_20 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD0RG_1LA0LE_1LF1LD_0LB0LD_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_548_21 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1RE_0LA1LC_0LE1RF_0LG---_1RB1LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_548_22 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1RG_0LA1LE_0LD1LF_1RB1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_548_23 : ~halts (TM_from_str "1RB1LD_1RC0RE_0RD0RC_1LA0LA_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_0LD0LC_1RA0RA_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_548_24 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1RB0LF_1LD1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.
