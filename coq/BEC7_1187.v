(* BEC7_1187.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1187) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1187_00 : ~halts (TM_from_str "1RB1RD_1LC---_1RE0RA_0RC0LG_1RF1RE_1LD0RE_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1LE0LA_0LC0RG_1LF1LE_1RD0LE_0RD1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1187_01 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA0RD_1RG1LE_1LB1RF_1RE0RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA0LD_1LG1RE_1RB1LF_1LE0LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1187_02 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LB_1RE1LB_---1LF_1LA1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RB_1LE1RB_---1RF_1RA1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1187_03 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LC_0RA0RE_0RF0LB_0LD0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RC_0LA0LE_0LF0RB_0RD0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1187_04 : ~halts (TM_from_str "1RB1RD_1LC1RF_---1RD_1LE0RD_0LE1LA_0RG1RG_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_---1LD_1RE0LD_0RE1RA_0LG1LG_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1187_05 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LA1RC_1LE0RD_0LE1LA_0RC0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_0RA1LC_1RE0LD_0RE1RA_0LC0LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1187_06 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LF0LF_1LG1LD_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1187_07 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LG_1LF0LF_1LA1LD_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1187_08 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1RC_1LA0LE_0LF1LE_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1187_09 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RF1LD_0RA1LG_0RC---_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LE_1LF1RD_0LA1RG_0LC---_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1187_10 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0RA_0LE1LG_1RG0LF_0LD1RG_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD0LA_0RE1RG_1LG0RF_0RD1LG_1LC1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A F F (@nil Sym) (@nil Sym) [0;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1187_11 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD0LE_1LE0LD_0RA1RF_---1RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LB_1RD0RE_1RE0RD_0LA1LF_---1LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1187_12 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RG_0RA1LF_1LF1RE_0LD0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD1LG_0LA1RF_1RF1LE_0RD0RF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1187_13 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_1LA0RG_1LF0RE_0LF0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_1RA0LG_1RF0LE_0RF0RA_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1187_14 : ~halts (TM_from_str "1RB1RE_1LB1RC_0RG1RD_1LA---_1LF0RE_0LF1LA_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RB1LC_0LG1LD_1RA---_1RF0LE_0RF1RA_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1187_15 : ~halts (TM_from_str "1RB1RE_1LC---_1LE1LD_1LE0LG_0RF1RA_1RA1RD_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1RE1RD_1RE0RG_0LF1LA_1LA1LD_0RC0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1187_16 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LE0LD_0LC1LB_0LF0RG_1RA1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RE0RD_0RC1RB_0RF0LG_1LA1LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1187_17 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RE1LD_1LC0LD_0RG1RA_---0RE_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_0LE1RD_1RC0RD_0LG1LA_---0LE_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1187_18 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_0LC1LB_0LD0RF_1LA---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1LA0RD_0RC1RB_0RD0LF_1RA---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1187_19 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_0LC1LB_1RG1RF_0RB---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1LA0RD_0RC1RB_1LG1LF_0LB---_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1187_20 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_0RA1LB_0RA0RF_---0LG_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_0LA1RB_0LA0LF_---0RG_1RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1187_21 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD1RC_0LD1LA_1LD0RE_0RC1RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD1LC_0RD1RA_1RD0LE_0LC1LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1187_22 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA1LD_1LC0LD_1RG0LB_1RA0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1LA1RD_1RC0RD_1LG0RB_1LA0LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1187_23 : ~halts (TM_from_str "1RB1RE_1RC1LA_0RD0RG_1LA---_1LF0RE_0LF0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RA_0LD0LG_1RA---_1RF0LE_0RF0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1187_24 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD0RC_0RD0LA_1LA0LF_---1LG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
