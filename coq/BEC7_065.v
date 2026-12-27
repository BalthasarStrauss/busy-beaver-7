(* BEC7_065.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 65) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_065_00 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1LC0LF_1LG1LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_065_01 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_1LF0LG_0RE0RA_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_065_02 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0RC_0RF0RA_1LF1LA_1LG0LA_1RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_065_03 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD---_1LA0RF_0LA1LD_1RD1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD---_1RA0LF_0RA1RD_1LD1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_065_04 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LD1LB_0LE1LC_1RA---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_065_05 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LD1LB_1LE1LB_1RD---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_065_06 : ~halts (TM_from_str "1RB0LF_0RC0LG_1RD1LC_1RE1LD_0LA0RE_0LB1LE_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_065_07 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD---_1LE0RD_0LE1LF_1RG1RD_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD---_1RE0LD_0RE1RF_1LG1LD_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_065_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA1LD_1RE1LG_0RB1RE_1LA1LF_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_065_09 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RC_1LE0LD_0RF0RA_0RG1RE_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1LC_1RE0RD_0LF0LA_0LG1LE_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_065_10 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1RE_1LA0LG_1LE0RC_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_065_11 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1LG0LA_0RB1LA_1RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_065_12 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1RE_1LA0LF_---1LG_1LE0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_065_13 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LA0LG_---1RD_1RG1LE") c0.
Proof. solve_bec7_vm 1000%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_065_14 : ~halts (TM_from_str "1RB0LG_0LC---_1LD1RC_1RG0RE_1LF1RE_0LD0LF_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1RD1LC_1LG0LE_1RF1LE_0RD0RF_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_065_15 : ~halts (TM_from_str "1RB0LG_0LC0RD_1RA0LD_0RB1LE_1LF---_1LB1RG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D B [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_065_16 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA0LD_1LE0LF_0RB1LB_1LG---_1LA1RG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_065_17 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_0RE1LA_1RF0RF_1LB0RF_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_065_18 : ~halts (TM_from_str "1RB0LG_0LC1RE_0LA1LD_1RE1LD_0LF0RE_0RD1LC_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_065_19 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LE1LD_1LC1LA_0RB0LE_1RB0RF_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_065_20 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0RC_0LE1LD_1RA0LF_1LC0LA_---1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_065_21 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RE0LD_1LB1RC_0RA0RF_---1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LE0RD_1RB1LC_0LA0LF_---1LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_065_22 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LC_1RA1LE_1LF0RD_0RF0LA_1RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_065_23 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RF1LD_0RD0LE_1RA1LE_1RB---_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_065_24 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0RE1LC_0LF0RD_1LC---_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.
