(* SBC7_107.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 107) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_107_00 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0RC0RE_1RF1RA_0LE0RA_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_107_01 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_1LC0RE_1RF1RC_1RD0RA_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_107_02 : ~halts (TM_from_str "1RB---_1LC1LG_1RG0LD_0LE1LA_0RF0LB_1LB1RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1LG0RD_0RE1RA_0LF0RB_1RB1LG_1RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_107_03 : ~halts (TM_from_str "1RB---_1LC1RA_0LB0LD_1RE1LC_1LF1RG_1RE1LF_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_107_04 : ~halts (TM_from_str "1RB---_1LC1RA_1LD0LC_1RE0RG_1LD0RF_1RD1LA_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_107_05 : ~halts (TM_from_str "1RB---_1LC1RA_1RG0RD_0RB0LE_1LF1LB_0LD0LF_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1LG0LD_0LB0RE_1RF1RB_0RD0RF_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_107_06 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LE0RB_0RD1LF_0LG0LA_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RE0LB_0LD1RF_0RG0RA_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_107_07 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LE0RB_0RE1LF_0LG0LA_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RE0LB_0LE1RF_0RG0RA_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_107_08 : ~halts (TM_from_str "1RB---_1LC1RB_0LF0RD_1LA1LE_0RF1RG_0RB1RE_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_107_09 : ~halts (TM_from_str "1RB---_1LC1RB_1RB1LD_1LE0LC_1LF0RG_1RE1LA_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LB1RD_1RE0RC_1RF0LG_1LE1RA_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_107_10 : ~halts (TM_from_str "1RB---_1LC1RB_1RC0LD_0LB1RE_0RF1RA_0RG0LD_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_107_11 : ~halts (TM_from_str "1RB---_1LC1RC_0LA0LD_0LE1LC_1RE1RF_0RG1LB_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_107_12 : ~halts (TM_from_str "1RB---_1LC1RC_0LE1RD_1LG0LB_1RG0LF_1RD0RE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LC_0RE1LD_1RG0RB_1LG0RF_1LD0LE_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_107_13 : ~halts (TM_from_str "1RB---_1LC1RC_0LF0RD_1LE0LD_0LC0RG_1RG1RB_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LC_0RF0LD_1RE0RD_0RC0LG_1LG1LB_0LA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_107_14 : ~halts (TM_from_str "1RB---_1LC1RC_0LG0LD_1RE0LD_0LF0RA_1RA1LD_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
