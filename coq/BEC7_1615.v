(* BEC7_1615.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1615) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1615_00 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LD0LC_1RE1LC_1RF0RE_0LA1RE_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1615_01 : ~halts (TM_from_str "1RB1LG_1LB1LC_1RD1LC_1RE0RD_0LF1LC_0LA1LE_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1615_02 : ~halts (TM_from_str "1RB1LG_1LC---_1RF0LD_0RE1LB_0LC0RD_1RE1RA_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1615_03 : ~halts (TM_from_str "1RB1LG_1LC1LC_0LG1RD_1RE1LD_1RF0RE_0LB1RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1615_04 : ~halts (TM_from_str "1RB1LG_1LC1LF_1LD1LB_1RE0LG_0RE0RB_1RE0LF_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1615_05 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RD1LC_1RE0RD_0LB0RE_1RB0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1615_06 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1LD_0LG0RE_1RF1LE_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 1000%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1615_07 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1LD_1LF1LE_1RB1LE_0RF0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1615_08 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LE_0LF1LC_1RB1LE_1RB1RG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1615_09 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LE_1RF1LC_1RB1LE_0LG---_0LA0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1615_10 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RB_1RA1LE_1LF0LD_---0LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1615_11 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RC_0LA1LE_0LD1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1615_12 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RE_1RB1LE_1LF0RD_0LG---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1615_13 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD---_1RE1RC_1LE0LF_1LG0LG_1LA1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1615_14 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD1RB_1RE0LE_1RF1LD_0LA---_1LA1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1615_15 : ~halts (TM_from_str "1RB1LG_1RC0RG_0RD---_1RE0RC_1RF0LB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LG_0LD---_1LE0LC_1LF0RB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1615_16 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_1RB1LE_---0LF_1LD0LA_1RB0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1615_17 : ~halts (TM_from_str "1RB1LG_1RC1LB_1RD0RC_0LE0LC_1LA1LF_0LA0LE_---0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1615_18 : ~halts (TM_from_str "1RB1LG_1RC1LC_0RD1LC_1LA1LE_1RF0LE_0RF1RD_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1615_19 : ~halts (TM_from_str "1RB1RA_0RC0LF_1RD0RB_1RE0LA_1LF---_1LG1RF_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RF_1LD0LB_1LE0RA_1RF---_1RG1LF_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_1615_20 : ~halts (TM_from_str "1RB1RA_0RC1LF_0LD---_0RE0LC_1LF0RA_1LD0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RF_0RD---_0LE0RC_1RF0LA_1RD0LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C D [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1615_21 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0RB_1LE1RC_0RA0LF_1LE0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LG_1LD0LB_1RE1LC_0LA0RF_1RE0RF_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1615_22 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_1LB1RF_1RG0LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC1RB_1RB1LF_1LG0RE_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1615_23 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_0RF1RG_1LG---_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_0LF1LG_1RG---_0RD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1615_24 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_1LD1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1LF_1RD1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
