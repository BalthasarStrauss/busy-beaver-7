(* BEC7_129.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 129) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_129_00 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LF_1LE---_0RB0RE_0LG1LF_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_129_01 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0RE_0LD1RB_1RF1RC_1LG---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0LE_0RD1LB_1LF1LC_1RG---_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_129_02 : ~halts (TM_from_str "1RB1LC_1LB1RA_1LD0LC_0RE1RG_0RF1RD_1LA1RE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LA_1RD0RC_0LE1LG_0LF1LD_1RA1LE_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_129_03 : ~halts (TM_from_str "1RB1LC_1LC0LF_1LE0RD_0RC1RC_0LG1LF_1LA1RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RF_1RE0LD_0LC1LC_0RG1RF_1RA1LA_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_129_04 : ~halts (TM_from_str "1RB1LC_1LC0LG_1RD1LB_0LF0RE_1RC0RD_---1RA_1RD0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_129_05 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LD0LC_1RE0RA_1RF---_0RG1RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LB_0RD0RC_1LE0LA_1LF---_0LG1LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_129_06 : ~halts (TM_from_str "1RB1LC_1RC0LE_0LD0RF_1LE0LA_1LB0LG_0RC1RB_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_129_07 : ~halts (TM_from_str "1RB1LC_1RC0LG_1LD0RF_1LE1LA_1LB---_0RC1RB_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_129_08 : ~halts (TM_from_str "1RB1LC_1RC0LG_1LD0RF_1LE1LA_1RA---_0RC1RB_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_129_09 : ~halts (TM_from_str "1RB1LD_0LC1RG_1RF0LD_1RE1LA_1LE0RF_0RE1LB_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=01 *)
Lemma bec7_129_10 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA0LE_0LC0RF_1RE0RG_1LC---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_129_11 : ~halts (TM_from_str "1RB1LD_1LC1RA_1LD0LC_1LE0RF_1RF0LC_---0RG_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LA_1RD0RC_1RE0LF_1LF0RC_---0LG_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_129_12 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0RC_1LG1LE_0LF---_1LD0LA_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=11 *)
Lemma bec7_129_13 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RF_0LD0LE_0RA1LG_1RC0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LF_0RD0RE_0LA1RG_1LC0LF_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D [0] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=100 *)
Lemma bec7_129_14 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RG_0RE0LC_1RF1LE_1LD1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LG_0LE0RC_1LF1RE_1RD1LD_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat F D (@nil Sym) (@nil Sym) [1;1;0] [1;0;0] [1;0;1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_129_15 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LE_0LA1LC_1LF1LG_1LB---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_129_16 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LE_0LA1LE_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_129_17 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LG_0LA0RE_0LF---_1RE1LC_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_129_18 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RG_1LF0LE_0LF1LE_1RA1RD_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_129_19 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD0RG_1LA0LE_1LA1LF_0LD---_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_129_20 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD1LF_1LE0RB_---0LF_1LC1RG_0LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_129_21 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA0RB_1LA1LE_0LD0RF_1LD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_129_22 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LF0LE_1LF1RD_1RB0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_129_23 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RF0LE_1RC0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_129_24 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_0LF0LG_1RD1LC_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.
