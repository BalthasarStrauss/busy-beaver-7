(* BEC7_1047.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1047) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1047_00 : ~halts (TM_from_str "1RB0RD_1LC---_0LE1RD_1RF0RC_0RF0LE_1LG1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_0RE1LD_1LF0LC_0LF0RE_1RG1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1047_01 : ~halts (TM_from_str "1RB0RD_1LC---_1LD1RA_0RE0LB_1LF1RE_0RG0LF_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1RD1LA_0LE0RB_1RF1LE_0LG0RF_1LD1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_1047_02 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RD0LC_0LB1RE_0RF---_0RG0RF_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_0LD0RC_0RB1LE_0LF---_0LG0LF_1RA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1047_03 : ~halts (TM_from_str "1RB0RD_1LC1RA_1RA1LB_1LE0RA_0RF0LG_---0LD_1LB0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1047_04 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LD0RC_1RB1LE_0LG0LF_1RE0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1047_05 : ~halts (TM_from_str "1RB0RD_1RC1RA_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LA_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=10 *)
Lemma bec7_1047_06 : ~halts (TM_from_str "1RB0RE_0LC---_0RA1LD_1LC0LD_1LF1RC_1RG0RF_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_0LA1RD_1RC0RD_1RF1LC_1LG0LF_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1047_07 : ~halts (TM_from_str "1RB0RE_0LC---_1LE1LD_0LC0LB_1RF1LE_1RG0RF_0LC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1047_08 : ~halts (TM_from_str "1RB0RE_0LC0LF_0LD1LC_1RE0LC_1RA0RA_---0LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1047_09 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LF1RD_1LE---_0RB1LB_0LG0LC_1RE1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;0;1] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1047_10 : ~halts (TM_from_str "1RB0RE_0RC---_0RD0RF_1LE1RA_1LF0LA_1RG0LF_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_0LD0LF_1RE1LA_1RF0RA_1LG0RF_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1047_11 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0RA_0RA0LG_1RF0LD_1LD1RE_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1RD0LA_0LA0RG_1LF0RD_1RD1LE_1RC1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G F [1] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1047_12 : ~halts (TM_from_str "1RB0RE_0RC1LE_1RD1RC_1LB1RF_1LB0LE_---0RG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RE_1LD1LC_1RB1LF_1RB0RE_---0LG_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1047_13 : ~halts (TM_from_str "1RB0RE_1LC---_0RD1RC_1LE1RA_1LF1RD_0RD0LG_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0LD1LC_1RE1LA_1RF1LD_0LD0RG_1LC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1047_14 : ~halts (TM_from_str "1RB0RE_1LC0LB_0RA0LD_1RE0LG_1LB1RF_1RE0RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_0LA0RD_1LE0RG_1RB1LF_1LE0LF_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1047_15 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LE0LD_1LB---_1RF0LE_0RF0RA_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1047_16 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LA0LD_1LB0LC_0LG0RF_1LA0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RA0RD_1RB0RC_0RG0LF_1RA0LA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1047_17 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_1RD---_0RE1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_1LD---_0LE1RG_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1047_18 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LE0LD_1LB0LD_0RF0LE_0RB---_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_0RE0RD_1RB0RD_0LF0RE_0LB---_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1047_19 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RE0LD_1LB0LC_---0RF_1RB1RC_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1LE0RD_1RB0RC_---0LF_1LB1LC_1LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=010 *)
Lemma bec7_1047_20 : ~halts (TM_from_str "1RB0RE_1RC---_1RD1RA_0LE1RG_0RF1RF_0LG0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1LD1LA_0RE1LG_0LF1LF_0RG0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B F F [1] [0] [0;1;0] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1047_21 : ~halts (TM_from_str "1RB0RE_1RC0RC_0LD0RB_1RB1LE_1LG1RF_0LA1LF_0LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1047_22 : ~halts (TM_from_str "1RB0RE_1RC0RC_0RD---_1RE0LA_1LF1RD_0LG0LF_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LC_0LD---_1LE0RA_1RF1LD_0RG0RF_1LA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1047_23 : ~halts (TM_from_str "1RB0RE_1RC0RD_0RD0RG_1RE---_1LF1RE_0LA0LF_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LD_0LD0LG_1LE---_1RF1LE_0RA0RF_0RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1047_24 : ~halts (TM_from_str "1RB0RE_1RC1LA_0RD0RG_1LA1RD_1LF1RE_0LA0LF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RA_0LD0LG_1RA1LD_1RF1LE_0RA0RF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
