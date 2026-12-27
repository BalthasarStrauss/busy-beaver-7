(* BEC7_1573.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1573) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1573_00 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RA1LD_1LE---_1RF1LF_1LA0LG_0LF1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1573_01 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LG1RD_0RE0RB_1LE0LF_1LA1LB_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1573_02 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LC_0LE0RD_0RA1RA_0LG0LF_1LB---") c0.
Proof. solve_bec7_vm 1000%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_1573_03 : ~halts (TM_from_str "1RB1LF_0RC0RC_1LD0RE_1LB1RA_1RC0RD_1LC0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LC_1RD0LE_1RB1LA_1LC0LD_1RC0RG_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E G G [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1573_04 : ~halts (TM_from_str "1RB1LF_0RC1LF_1RD0RB_0LE0RD_0LA1RE_1LG---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1573_05 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LC_1RA0LE_1RF0RE_0LA0LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1573_06 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LE1LD_1LA0RD_0LF0RA_0LG---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1573_07 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LC1LD_1RF1RE_1RB1LE_0LA1LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1573_08 : ~halts (TM_from_str "1RB1LF_1RC0RC_0LD0RD_1RA1LE_1RC0LE_0RG1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LC_0RD0LD_1LA1RE_1LC0RE_0LG1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1573_09 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0RB_1RA1LC_1LF0RB_1LA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F E B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_1573_10 : ~halts (TM_from_str "1RB1LF_1RC1RA_1RD1RD_1RE0RD_1LA1RC_0LF1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LA_1LD1LD_1LE0LD_1RA1LC_0RF1RG_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D F F [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1573_11 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RB_0RA0LE_0LD1LC_0LD---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD0LB_0LA0RE_0RD1RC_0RD---_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1573_12 : ~halts (TM_from_str "1RB1LG_0LB1RC_1RD0RD_1RE1RD_1LF0RE_0LF0LA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB1LC_1LD0LD_1LE1LD_1RF0LE_0RF0RA_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1573_13 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0LF_1LE---_0LC1RB_1RA1LA_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1573_14 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LD0RB_0RE0LG_---0RF_1LF0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1573_15 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LD1RA_0LE1RE_0RA0LF_1LE0LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LD_1RD1LA_0RE1LE_0LA0RF_1RE0RD_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A F F (@nil Sym) (@nil Sym) [0;0;1] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1573_16 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD0RB_1LE1LD_0LA0LF_1RA0LD_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_1573_17 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RE1LD_1RB1LD_0LF1RC_0LG---_0LA1LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1573_18 : ~halts (TM_from_str "1RB1LG_1LC1LC_0LG1RD_1RE1LD_1RF0RE_0LB0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1573_19 : ~halts (TM_from_str "1RB1LG_1LC1LD_0LG1RB_1RE1LD_0RF0RE_0LB0RC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1573_20 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0LE_1LA0LC_1LF0RD_0LD1RF_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1573_21 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0LE_1RE1RB_0LF1RE_---0LG_1LA1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1573_22 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD1RB_1RE1LF_1LD---_1RG0LF_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1573_23 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD---_0LE1LD_1RA0LD_1LE0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD---_0RE1RD_1LA0RD_1RE0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1573_24 : ~halts (TM_from_str "1RB1LG_1RC1LD_1LD0LE_1RF1LC_1RD1LA_0LE0RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
