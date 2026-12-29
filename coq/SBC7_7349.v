(* SBC7_7349.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7349) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7349_00 : ~halts (TM_from_str "1RB1LB_1RC0RG_0RD0LF_1RE0RA_1LC1RA_1LD1LC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7349_01 : ~halts (TM_from_str "1RB1LB_1RC0RG_0RD0RA_1RE0LF_1RF0LF_1LE1LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7349_02 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0LA_1LE1RD_1RF0LD_---0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111111 d1a=1 *)
Lemma sbc7_7349_03 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0LF_0RA1LE_1LA1LC_---0LE_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LG_1RD0RF_0LA1RE_1RA1RC_---0RE_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111111 d1a=1 *)
Lemma sbc7_7349_04 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0LF_0RA1LE_1LA1LC_---0LE_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LG_1RD0RF_0LA1RE_1RA1RC_---0RE_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7349_05 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0RB_1LE0LE_1LA1LF_1LC---_1RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7349_06 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0RF_0RA0LE_1LD0LC_1RB0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7349_07 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0RF_0RA0LE_1LD0LC_1RB0LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7349_08 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0RF_0RA0LE_1LD0LE_1RB0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7349_09 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0RF_0RA0LE_1LD0LE_1RB0LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7349_10 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0RF_0RA0LE_1LD1RF_0LD0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7349_11 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD1RE_0LA1LD_1RF0RF_1LG0RC_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7349_12 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD1RE_1LE0RA_1RD0LF_1LE0LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_7349_13 : ~halts (TM_from_str "1RB1LB_1RC0RG_1RD---_1LE1RA_1RD0LF_1LD0LE_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LG_1LD---_1RE1LA_1LD0RF_1RD0RE_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_7349_14 : ~halts (TM_from_str "1RB1LB_1RC0RG_1RD---_1LE1RA_1RD0LF_1LD0LE_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LG_1LD---_1RE1LA_1LD0RF_1RD0RE_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0] 15000%N. Qed.
