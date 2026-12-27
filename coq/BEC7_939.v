(* BEC7_939.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 939) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_939_00 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA0LE_0LG0RF_0RE0LD_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=01 *)
Lemma bec7_939_01 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_---0RF_0LD0RG_0LF0RF") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_939_02 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_0LF0RE_0LG---_1RF1LA") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=01 *)
Lemma bec7_939_03 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_0LG0RF_0LC0RE_1RF---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=01 *)
Lemma bec7_939_04 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LC0LD_1LA1LF_0RC0RB_0LG0RF_1LE---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D E B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_939_05 : ~halts (TM_from_str "1RB1LD_1LB1LC_0LD---_1RE0LA_1RF1LE_1RG0RF_0LB0LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_939_06 : ~halts (TM_from_str "1RB1LD_1LC1RA_0RF0RA_0LE0LC_0RF0LE_1RG---_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LA_0LF0LA_0RE0RC_0LF0RE_1LG---_1RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_939_07 : ~halts (TM_from_str "1RB1LD_1RC0LD_0RD0RG_0RE0LA_1LF1RE_1LA0LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RD_0LD0LG_0LE0RA_1RF1LE_1RA0RF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_939_08 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LA0RC_0LE1LD_0RC0LF_1LC1LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_939_09 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA0RE_0LF1LC_0RC1LF_0RG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_939_10 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0LE_1LE1LB_---1RF_1RB1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=11 *)
Lemma bec7_939_11 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RC_0LD1LE_1RF0RA_1RG0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LC_0RD1RE_1LF0LA_1LG0LF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=11 *)
Lemma bec7_939_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_1RF0RE_1RG0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_1LF0LE_1LG0RD_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_939_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_1RF0RF_1LB1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_1LF0LF_1RB1RG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_939_14 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0RD_1LF1LA_0LG---_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_939_15 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RF0LE_1RC0LF_---1LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_939_16 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LA0LE_1LB0LF_1LG1LE_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_939_17 : ~halts (TM_from_str "1RB1LD_1RC1LB_0RD0RC_1RE0LF_1LA1RE_0LG1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_939_18 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_0LG0LE_1LB0LF_0RB1LE_1LF---") c0.
Proof. solve_bec7_vm 1000%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_939_19 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_1RF0LE_1LB0LB_1RB1RG_1RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_939_20 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA0RC_1RC0LB_1LF0LG_0RA1LE_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_939_21 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LE1LD_1RC1LB_1LA0RG_1RA0RB_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_939_22 : ~halts (TM_from_str "1RB1LE_0LC0RG_0LE1LD_1RA1LB_1LA0RF_---0RD_1RA0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E G A [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_939_23 : ~halts (TM_from_str "1RB1LE_0LC1LF_1RD0RC_1LA0LE_0LD0RG_1RC1LF_0RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_939_24 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD0RF_1LB0LC_1LC1RG_1RA---_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LA_0RD0LF_1RB0RC_1RC1LG_1LA---_0LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.
