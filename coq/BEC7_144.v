(* BEC7_144.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 144) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_144_00 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RF0LD_1LE1RG_0RA0LE_0RB1RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LF0RD_1RE1LG_0LA0RE_0LB1LA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_144_01 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD1LC_1LE0LF_0RF---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_144_02 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD1LB_1RE0RC_0LA1LB_1LD1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_144_03 : ~halts (TM_from_str "1RB0LF_1RC0RF_0RD1RG_1LE0LF_1RA---_0RE1LG_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_0LD1LG_1RE0RF_1LA---_0LE1RG_1LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C G G (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_144_04 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB0LE_---1RF_1LG1LA_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_144_05 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1LG0LA_0RB1LA_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_144_06 : ~halts (TM_from_str "1RB0LF_1RC1RB_0RD---_1RE0RC_1LF0LB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_0LD---_1LE0LC_1RF0RB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_144_07 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD---_1RE1RD_1LA0RD_0LA1LE_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD---_1LE1LD_1RA0LD_0RA1RE_1LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_144_08 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA0LD_1LE1LF_0RB---_0LA---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E B [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_144_09 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LG0LD_1LE1LB_0LF---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_144_10 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_0LE1LA_1RF1RB_1LB0RF_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_144_11 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_0RE1LA_1RF0LF_1LB0RF_---1RB") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_144_12 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RD1LC_0RE0RD_0LF1LC_1LE0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_144_13 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RD1LC_1RE0RD_0LE1LF_0LA0RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_144_14 : ~halts (TM_from_str "1RB0LG_0LC1LF_1RF1LD_0LE1LA_1LB0RE_1RE1LB_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_144_15 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RD1LC_0RE0RD_0LF1RB_1LE0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_144_16 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RD1LC_1RE0RD_0LE1LF_0LA0RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_144_17 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RF_1RE1RD_1LF0RE_0RD1LA_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD1LF_1LE1LD_1RF0LE_0LD1RA_1RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_144_18 : ~halts (TM_from_str "1RB0LG_0RC0RB_0LD1LF_1LE---_0LA1LD_1RB1LF_0LC1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_144_19 : ~halts (TM_from_str "1RB0LG_1LC0LD_1LF0LD_1RE0LD_0RE0RB_0LA1LA_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_144_20 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LG1LD_1LE1LB_1LA---_0RB1RA_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_144_21 : ~halts (TM_from_str "1RB0LG_1LC1LG_---1LD_0LE0RD_1RF1LA_1RD1LF_1RF0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_144_22 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RE0LD_1LB0LC_---0RF_1LG1RC_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1LE0RD_1RB0RC_---0LF_1RG1LC_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_144_23 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RG0LD_0LE0LC_0LF0RA_1RF0RB_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1LG0RD_0RE0RC_0RF0LA_1LF0LB_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_144_24 : ~halts (TM_from_str "1RB0LG_1LC1RB_0LA0LD_1RE0LD_0RE0RF_0LB1RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
