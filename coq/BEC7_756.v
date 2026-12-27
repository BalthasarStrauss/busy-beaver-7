(* BEC7_756.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 756) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_756_00 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0LF_0LB1LA_1RB---_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_756_01 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LA1RC_1RG0RF_---0LG_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_756_02 : ~halts (TM_from_str "1RB1LE_1RC1LD_1RD0RC_0LA1LD_1LF1LD_0LG---_0LE1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_756_03 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD0RC_0LE0LB_1LG1RF_0LA1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_756_04 : ~halts (TM_from_str "1RB1LF_0LC---_1LA0RD_0RE1RG_1RC1RE_1RC0LF_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RA0LD_0LE1LG_1LC1LE_1LC0RF_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_756_05 : ~halts (TM_from_str "1RB1LF_0LC0RE_0LF1LD_0RB1LB_1RA0RB_1LA0RG_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F E B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_756_06 : ~halts (TM_from_str "1RB1LF_0LC1LF_1LD1LB_1LE0LB_1RA---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_756_07 : ~halts (TM_from_str "1RB1LF_0RC0LF_0LD1RC_1LE0RB_1LB0LB_0LG1RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C [1;0] [0;0] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_756_08 : ~halts (TM_from_str "1RB1LF_0RC0RG_0LD0LC_1LE0RE_0RA1LC_1LA---_0LA0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_756_09 : ~halts (TM_from_str "1RB1LF_1LB0RC_---1RD_0RE0RD_1RF0RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB0LC_---1LD_0LE0LD_1LF0LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_756_10 : ~halts (TM_from_str "1RB1LF_1LC---_1LE0RD_1RC1RD_1RG0LF_0LE1LF_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_1RE0LD_1LC1LD_1LG0RF_0RE1RF_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_756_11 : ~halts (TM_from_str "1RB1LF_1LC---_1RD1LC_1RE0RD_0LF0RG_0LA1LE_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_756_12 : ~halts (TM_from_str "1RB1LF_1LC0LB_1RD1LB_1RE0RD_0LA1RG_0LE---_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat B D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_756_13 : ~halts (TM_from_str "1RB1LF_1LC0LF_---1LD_1LE0LD_0RF0LB_1RG0RA_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RF_---1RD_1RE0RD_0LF0RB_1LG0LA_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_756_14 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LA1LD_1LE0RE_1RC1RB_0RB0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RA1RD_1RE0LE_1LC1LB_0LB0RG_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_756_15 : ~halts (TM_from_str "1RB1LF_1LC1RG_1LA1LD_1LE1LC_0LF---_1LC0LF_1RB0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat C G B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_756_16 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RD1RC_1LE0RC_0RA0LF_0LE1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_1LD1LC_1RE0LC_0LA0RF_0RE1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F D [1] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_756_17 : ~halts (TM_from_str "1RB1LF_1RC---_1RD1LC_1RE0RD_1LA0LC_0LG1LG_0RE1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_756_18 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1LC_0LE0RD_1RC1LB_1LG0LA_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_756_19 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RA_1LF1LE_0LF0RD_1LA0RG_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_756_20 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0LF_1LE1RB_0LC1RE_1LA1LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_756_21 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RB_1LE1RG_---0LF_1LA1LG_0LE0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_756_22 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1RG_1LE0RD_0LE0LA_---1LA_0LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LC_1LD1LG_1RE0LD_0RE0RA_---1RA_0RF1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_756_23 : ~halts (TM_from_str "1RB1LF_1RC1LA_1RD0LC_1LE0RD_0LB1LE_0RC0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_756_24 : ~halts (TM_from_str "1RB1LF_1RC1LA_1RD0LG_1LE0RD_0LB1LE_1RE0LC_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.
