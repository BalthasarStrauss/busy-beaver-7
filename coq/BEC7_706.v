(* BEC7_706.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 706) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_706_00 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE0LD_1LB---_1RF0RF_1RA1LF_0LB1RC") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_706_01 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF0LD_1RE---_1LE0LB_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_706_02 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LD1RB_0LG0LE_0LF---_1RA1LF_1LG0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_706_03 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RD1LD_0LE0LG_1RA1LE_---0RB_1LG0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_706_04 : ~halts (TM_from_str "1RB0RA_1LC1LE_0RC1RD_1RA0LB_0LF1LD_1RA1LG_1LF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_706_05 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB0RD_1LF0LE_1LD0LG_1LC1LD_---1RB") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_706_06 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB1LD_1LE0LF_0LF---_1LG0LD_1LC1LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat G A B [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_706_07 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RD0LC_1RE0RG_1LG1RF_0RG---_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LD0RC_1LE0LG_1RG1LF_0LG---_1RA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_706_08 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RF0LD_1LE0LF_1LC---_1LG0LG_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_706_09 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LF1LD_0LE---_1LB0LE_1RG0LA_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_706_10 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA1LD_1LE---_0LF0LF_0LG1LF_1RC1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_706_11 : ~halts (TM_from_str "1RB0RA_1RC0LB_1LD---_1LB1LE_0RF0LB_0RG1RF_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RB_1RD---_1RB1RE_0LF0RB_0LG1LF_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_706_12 : ~halts (TM_from_str "1RB0RA_1RC0LC_0LD0LF_1LE1LB_0RC0LG_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_706_13 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD1LG_1LF0LE_1LC1LD_1RA1LD_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_706_14 : ~halts (TM_from_str "1RB0RA_1RC1RB_0LD1LG_1RA1LE_1LD0LF_1LC0LB_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_706_15 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1RF_1LE1RD_0RC0LE_0LE0RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD1LF_1RE1LD_0LC0RE_0RE0LB_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_706_16 : ~halts (TM_from_str "1RB0RB_0LC1LE_1LE0LD_0RB1LG_1RF1LC_1RA0RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=011 *)
Lemma bec7_706_17 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD0LD_1LE0LC_1LF1LC_0RG---_0RA1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_706_18 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1RD_0RE---_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1LD_0LE---_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_706_19 : ~halts (TM_from_str "1RB0RB_0RC1RE_1RD0LA_1LE1RC_1RA0LF_1LD0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LE_1LD0RA_1RE1LC_1LA0RF_1RD0RG_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_706_20 : ~halts (TM_from_str "1RB0RB_1LC0LG_1RD0LD_1LE1RF_0RA0LE_1RD0RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RG_1LD0RD_1RE1LF_0LA0RE_1LD0LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_706_21 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD1LD_1RE0LC_1RG1RF_---1LC_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD1RD_1LE0RC_1LG1LF_---1RC_1RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_706_22 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LA1LE_1LB1LG_1RF1LE_0RC0RF_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_706_23 : ~halts (TM_from_str "1RB0RC_0LC1RE_1RB1LD_1LC0LF_0RG0RA_1RB0LD_0RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_706_24 : ~halts (TM_from_str "1RB0RC_0RC0RG_1RD1RC_1LE0RD_0LE0LF_1RA1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LG_1LD1LC_1RE0LD_0RE0RF_1LA1RF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
