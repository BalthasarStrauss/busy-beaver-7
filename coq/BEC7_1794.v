(* BEC7_1794.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1794) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1794_00 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RB_1LE0LD_0LF1LC_1LA1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1794_01 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LA_1LE---_0RF1LC_1RC1LF_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1794_02 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LA_1RD1LE_1LF0LF_1RC1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1794_03 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RC_1LE0LF_1LF0RD_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1794_04 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RC_1RE0LE_0LF1LE_1LA---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1794_05 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD1LC_1RE0LD_0RE0RF_1LA1RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1794_06 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA1RE_1LC---_1RC0RF_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1RA1LE_1RC---_1LC0LF_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1794_07 : ~halts (TM_from_str "1RB1LG_1LB1LC_1RD0LC_0RD1RE_1LF0RE_0LB0LA_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1794_08 : ~halts (TM_from_str "1RB1LG_1LC---_0LF1LD_1RE1LD_1RC0RE_0LG1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1794_09 : ~halts (TM_from_str "1RB1LG_1LC0LC_1RD0LC_0RD1RE_1LE1LF_0LA0RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1794_10 : ~halts (TM_from_str "1RB1LG_1LC0LG_1LD0LB_1RE1LD_0RF0RE_0LG0RD_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1794_11 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LC0LD_1RD1RE_0RB1RF_---0LA_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RC0RD_1LD1LE_0LB1LF_---0RA_0RD0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1794_12 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_1RE0RF_1LF1RD_1RB0LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_1LE0LF_1RF1LD_1LB0RA_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=0 d1=01 *)
Lemma bec7_1794_13 : ~halts (TM_from_str "1RB1LG_1LC1RA_1LD0LC_0RE0LE_---0LF_1RF0RA_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1RD0RC_0LE0RE_---0RF_1LF0LA_0LF0RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat A C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1794_14 : ~halts (TM_from_str "1RB1LG_1RC0LG_0LD0RF_0LG0LE_---1LF_1RA1LC_1LB0RC") c0.
Proof. solve_bec7_vm 500%N 4%nat G F A [0] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1794_15 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LE_1LA1LE_0LA1LF_1RB0LC_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1794_16 : ~halts (TM_from_str "1RB1LG_1RC1LD_0LB1LD_0LG1LE_1RF1LE_1RC0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1794_17 : ~halts (TM_from_str "1RB1LG_1RC1LE_1RD0RC_0LB1RD_1LF1RC_---1RA_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1794_18 : ~halts (TM_from_str "1RB1RA_0LC1LB_1LF1LD_0LE0LF_1LB---_1RG1LC_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1794_19 : ~halts (TM_from_str "1RB1RA_0RC---_1LD0RC_0LD0LE_1RF1LE_0RG0RA_1LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD0LC_0RD0RE_1LF1RE_0LG0LA_1RG1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1794_20 : ~halts (TM_from_str "1RB1RA_0RC1RE_1RD0RB_0LB1RC_1LF---_1LG0LF_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LE_1LD0LB_0RB1LC_1RF---_1RG0RF_0LA0RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1794_21 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0LE0RD_1RF0LE_1RG---_1RA1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1794_22 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RF0LD_0LE0RD_1LB0LD_1LB1RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LF0RD_0RE0LD_1RB0RD_1RB1LG_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1794_23 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_---1RG_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_---1LG_0RD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1794_24 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_0LD1RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_0RD1LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
