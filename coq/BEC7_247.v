(* BEC7_247.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 247) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_247_00 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0LA_0RF1LE_0LE0LC_---1RB_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD0RA_0LF1RE_0RE0RC_---1LB_1RD0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E D [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_247_01 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD1RB_0LE---_1LA0LE_1RA1LE_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_247_02 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LA1LD_1LE---_0LB1RA_1RB0RB_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_247_03 : ~halts (TM_from_str "1RB1LG_0LC1LA_1LC0LD_1RE1LD_1RF0RE_1LB0RF_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_247_04 : ~halts (TM_from_str "1RB1LG_0LC1RE_0LD0LB_1LA1LD_0RF0RE_0RB---_0LF0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [0;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_247_05 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LA_1LE0LF_1LF1LD_1RC1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_247_06 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LG_1LD0LE_1RF1LE_1LC0RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_247_07 : ~halts (TM_from_str "1RB1LG_1LC---_1LD1RC_0LE0LD_1RE0RF_1LD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_1RD1LC_0RE0RD_1LE0LF_1RD0LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_247_08 : ~halts (TM_from_str "1RB1LG_1LC0LD_1LF1LA_1RE0LD_0RE0RF_1LG0RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_247_09 : ~halts (TM_from_str "1RB1LG_1LC0LF_1LE0RD_0RB0RD_1LA0LG_1RD1LF_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_247_10 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RD0LD_1LE0LG_1RF1LE_0RB0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_247_11 : ~halts (TM_from_str "1RB1LG_1LC1LB_1RD0LB_0LF0RE_0RD1RC_1LB1LA_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_247_12 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_0LE1RF_1LB0RA_0RE1RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_0RE1LF_1RB0LA_0LE1LC_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_247_13 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LD1RC_1LA0LD_0RF0LE_1RA0RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_1RD1LC_1RA0RD_0LF0RE_1LA0LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_247_14 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RD1LC_1RE0RD_0LB1LC_0LG---_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_247_15 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1LD_0LE0RD_1LA0LF_1LE---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_247_16 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LF_0RF1LE_0LG1LC_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_247_17 : ~halts (TM_from_str "1RB1LG_1RC1RB_0RD---_1RE0RC_1RF0LB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LB_0LD---_1LE0LC_1LF0RB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_247_18 : ~halts (TM_from_str "1RB1RA_0RC0RB_1RD1LA_0LE1LF_0RA0LF_1LD0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_247_19 : ~halts (TM_from_str "1RB1RA_1LC---_---1LD_1RE0RF_0RA1RD_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC---_---1RD_1LE0LF_0LA1LD_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_247_20 : ~halts (TM_from_str "1RB1RA_1LC0LG_0LA1LD_0LE0LD_0RF0LF_0RG---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RG_0RA1RD_0RE0RD_0LF0RF_0LG---_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_247_21 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC0LC_1LB0RF_1LD1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC0RC_1RB0LF_1RD1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_247_22 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_0LE0LF_1RE0RA_---0LG_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_0RE0RF_1LE0LA_---0RG_0LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_247_23 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LA1RF_1RG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RA1LF_1LG0LA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_247_24 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LF0RA_0RG1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RF0LA_0LG1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
