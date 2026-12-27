(* BEC7_1493.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1493) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1493_00 : ~halts (TM_from_str "1RB0LC_0LB1RC_1LA0RD_1RE0RF_1LG1LB_1LC---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB1LC_1RA0LD_1LE0LF_1RG1RB_1RC---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1493_01 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA1LG_0RE1RA_0LF0RD_1LC---_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1493_02 : ~halts (TM_from_str "1RB0LC_0RC1LE_1RD1LF_0LB0RD_1RC---_1LC1LG_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1493_03 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RG1LD_1RE---_1LF1RE_0RC0LF_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_1LG1RD_1LE---_1RF1LE_0LC0RF_0LB0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1493_04 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1LE1RD_1LF0LE_1RC0LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0LA_1RE1LD_1RF0RE_1LC0RE_0LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1493_05 : ~halts (TM_from_str "1RB0LD_0LC0RB_1LA1LB_1RE0LG_1RF1LE_0RB0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1101 *)
Lemma bec7_1493_06 : ~halts (TM_from_str "1RB0LD_0RC0RD_0LD1RF_1LA1LE_0LA1LE_0RE1RG_0RB---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat D G (@nil Sym) (@nil Sym) [1;1;0;0] [1;1;0;1] [0;0;1;1] [1;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1493_07 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LC1RA_0RA1RE_1LF---_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RC1LA_0LA1LE_1RF---_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1493_08 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF1LD_1LA1LD_0RB1RE_0LG0LA_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1493_09 : ~halts (TM_from_str "1RB0LD_1LC1LA_1LD1LC_1RE0LC_0LG0RF_0RE1RD_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1493_10 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_0LG1LC_0LA1RF_0LC---_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_0RG1RC_0RA1LF_0RC---_1RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1493_11 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_0LA1LC_1RC1RF_1RG---_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LG_0RA1RC_1LC1LF_1LG---_1LC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1493_12 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD0RC_1LG1LE_1LA1LF_0LA0RF_1RE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1493_13 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RG_0LE1LC_1LB0RF_---0LD_1RB0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1493_14 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1LB1LG_1LA1LE_0RB1RA_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1493_15 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD1RC_1LA0RC_0LA1LD_1RD1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LF_1LD1LC_1RA0LC_0RA1RD_1LD1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1493_16 : ~halts (TM_from_str "1RB0LE_0RC1LA_0LD1RF_1LB0LC_0RC---_1LC1RG_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RA_0RD1LF_1RB0RC_0LC---_1RC1LG_0LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D B [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=011 *)
Lemma bec7_1493_17 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD0RG_1LE---_0LF1RF_0LA1LF_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LC_1RD0LG_1RE---_0RF1LF_0RA1RF_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1493_18 : ~halts (TM_from_str "1RB0LE_0RC1RD_0LD---_0LE1RA_0LA1LF_1LA0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_0RD---_0RE1LA_0RA1RF_1RA0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1493_19 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RF_1RC1RG_0LA1LE_1RC1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LF_1LC1LG_0RA1RE_1LC1LF_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1493_20 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LG1LD_1RA1LB_1LA1LE_0RB0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1493_21 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA1LD_1LB1LB_1LA1LE_0RG1RA_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1493_22 : ~halts (TM_from_str "1RB0LE_1LC1LB_1RE0LD_0LB1LA_1LG1RF_1LC0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1493_23 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD1RE_1RA1LD_1RA0RF_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD1LE_1LA1RD_1LA0LF_0RC0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1493_24 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RC_1LA0RC_0LA1LD_1RG1LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LC_1RA0LC_0RA1RD_1LG1RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
