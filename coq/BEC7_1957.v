(* BEC7_1957.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1957) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1957_00 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0RF0RE_1RG1RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0LF0LE_1LG1LC_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1957_01 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0RG1RF_0LB---_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0LG1LF_0RB---_1LB1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1957_02 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RG1LD_1RB0LD_0RB1RF_1LA0RC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LG1RD_1LB0RD_0LB1LF_1RA0LC_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1957_03 : ~halts (TM_from_str "1RB1RA_1LC1RA_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LA_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1957_04 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LE1LD_1RB0LD_1RG0RF_0RB---_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LE_1RE1RD_1LB0RD_1LG0LF_0LB---_1RA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1957_05 : ~halts (TM_from_str "1RB1RA_1LC1RF_---1LD_0RD1LE_1RA0LC_1RG1LF_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1957_06 : ~halts (TM_from_str "1RB1RB_0RC0LF_1RD0RA_1RE0RG_1LB0RD_0LB1LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1LD0LA_1LE0LG_1RB0LD_0RB1RE_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1957_07 : ~halts (TM_from_str "1RB1RB_1LC0RF_0RE1RD_---1RC_1LF1RA_1LG0RB_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_0LE1LD_---1LC_1RF1LA_1RG0LB_1LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_1957_08 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LD0LC_1RE0RF_1RA1RF_0RD0LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RD0RC_1LE0LF_1LA1LF_0LD0RB_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [1;0;0;0] [0;1;0;0] [1;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1957_09 : ~halts (TM_from_str "1RB1RC_0LC0LB_0RE1RD_1LB1RD_1LF0RG_0RA1LF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RB_0LE1LD_1RB1LD_1RF0LG_0LA1RF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1957_10 : ~halts (TM_from_str "1RB1RC_0LC0LB_0RE1RD_1LB1RD_1RC0RF_1RG---_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RB_0LE1LD_1RB1LD_1LC0LF_1LG---_1RA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1957_11 : ~halts (TM_from_str "1RB1RC_0LC0RB_1RA1RD_0LE1LG_0LF1LE_1RA0LD_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1957_12 : ~halts (TM_from_str "1RB1RC_0RC1RA_0LD0RD_1LE0RF_1RB0LE_0RG---_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LA_0RD0LD_1RE0LF_1LB0RE_0LG---_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1957_13 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RD1RC_1LE0RC_1RB0LF_0LE1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LG_1LD1LC_1RE0LC_1LB0RF_0RE1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1957_14 : ~halts (TM_from_str "1RB1RC_1LC0RB_0LD1LC_1RA1LE_1LD1LF_1RC0LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1957_15 : ~halts (TM_from_str "1RB1RC_1LC1RA_0RD0LC_0LB1RE_1RF---_0RG0LB_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LA_0LD0RC_0RB1LE_1LF---_0LG0RB_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1957_16 : ~halts (TM_from_str "1RB1RC_1RC---_1RD0RG_1LE0RC_0RD1LF_0LD0LF_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC---_1LD0LG_1RE0LC_0LD1RF_0RD0RF_0LA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1957_17 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0RC_0LD0LE_1RA1RC_---1RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD0LC_0RD0RE_1LA1LC_---1LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0101 *)
Lemma bec7_1957_18 : ~halts (TM_from_str "1RB1RC_1RC1RA_1LD0RA_1LF0LE_1LG1LD_1LB0LE_---1LC") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C A (@nil Sym) (@nil Sym) [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1957_19 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_---1LE_1RC0LE_1RG1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LF_---1RE_1LC0RE_1LG1LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1957_20 : ~halts (TM_from_str "1RB1RC_1RC1RE_1LD0RC_0LD1LA_0RF0RG_1LD1RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LE_1RD0LC_0RD1RA_0LF0LG_1RD1LF_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1957_21 : ~halts (TM_from_str "1RB1RD_1LC0RB_0LC0LD_0RE1LF_1RA1RG_1LD0RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LB_0RC0RD_0LE1RF_1LA1LG_1RD0LC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1957_22 : ~halts (TM_from_str "1RB1RD_1LC1RA_0RD0LC_1LE0RB_1LF0RC_1LB1LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LA_0LD0RC_1RE0LB_1RF0LC_1RB1RG_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1957_23 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RB0LD_0RE0LC_1RA0RF_0LG1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LA_1LB0RD_0LE0RC_1LA0LF_0RG1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1957_24 : ~halts (TM_from_str "1RB1RD_1RC---_0LA0RC_1LE0LF_1RC1LD_1LG1LG_0LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.
