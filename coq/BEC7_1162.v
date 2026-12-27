(* BEC7_1162.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1162) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1162_00 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RC_1LA0RB_1RD0LE_1LC0RG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1LC_1RA0LB_1LD0RE_1RC0LG_---1RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1162_01 : ~halts (TM_from_str "1RB1LE_1LC0LD_1RA1LD_0LB---_1RF1LE_0RG0RF_0LA0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1162_02 : ~halts (TM_from_str "1RB1LE_1LC0LD_1RA1LD_0LB---_1RF1LE_0RG0RF_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1162_03 : ~halts (TM_from_str "1RB1LE_1LC0RB_1RC0LD_1RE1RF_1LA0LA_1RD1LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1162_04 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LG0LD_0LE1LB_1LA0RC_1RA0RB_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1162_05 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RC_0LA1LD_1RA1LF_1RD0LG_0RA0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1162_06 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD1RC_---1RA_0LE1LF_1RD1RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD1LC_---1LA_0RE1RF_1LD1LG_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1162_07 : ~halts (TM_from_str "1RB1LE_1RC0RD_1RD1RF_0LE0LC_1LB1LA_0LA0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1162_08 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RC_0LD0LE_1RA1RC_1LG1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0LC_0RD0RE_1LA1LC_1RG1LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1162_09 : ~halts (TM_from_str "1RB1LE_1RC1LG_0RD0LA_1LB0RC_---1LF_0RB0LG_0LB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1162_10 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0RD_0LA---_1LA0LE_0RG0RA_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LF_1LD0LD_0RA---_1RA0RE_0LG0LA_1RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1162_11 : ~halts (TM_from_str "1RB1LF_0LC0LF_1RD1LB_1RE1LD_0LC0RE_1LG0LA_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1162_12 : ~halts (TM_from_str "1RB1LF_0LC0LG_1RD0RD_1RE1LD_0LA0RE_0LB1LC_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1162_13 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0LG_1LE0LB_0LF1LC_1LA0RC_0RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1162_14 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LD_0LF1LC_1LA0RG_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1162_15 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LE_1LD1RC_0LG1LF_1LA0RC_1LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1162_16 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_0LE0LG_1RC1LE_1LA---_1RG1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1162_17 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD0RB_0LD0LE_1LE1RA_0LA0LF_---0RD") c0.
Proof. solve_bec7_vm 1000%N 3%nat F C B [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1162_18 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD1RE_0LE0RD_0LA1LB_1LG---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1162_19 : ~halts (TM_from_str "1RB1LF_1LC---_1RD1LC_1RE0RD_0LF0LG_0LA1LE_0RA0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1162_20 : ~halts (TM_from_str "1RB1LF_1LC0LG_1LD0LB_1RE1LC_1RF0RF_0LA0RE_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1162_21 : ~halts (TM_from_str "1RB1LF_1LC0LG_1RD1LC_1RE0RD_0LF0LB_0LA1LE_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1162_22 : ~halts (TM_from_str "1RB1LF_1LC0RG_0RE0LD_1RC1RB_---1RA_1LA0LF_1RD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1162_23 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1LB_1RE1LD_0LC0RE_1LG0LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1162_24 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RB_1LE1LD_1RE0LF_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
