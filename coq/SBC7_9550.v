(* SBC7_9550.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9550) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9550_00 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LA1RD_---0RE_1LF1RB_0LA0LC_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_0RA1LD_---0LE_1RF1LB_0RA0RC_0RG1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9550_01 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LD0LC_1LE1LF_0RD---_0LG0LB_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_0RD0RC_1RE1RF_0LD---_0RG0RB_0LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_9550_02 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LD0LC_1LE1LG_0LF---_0RA0RF_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_0RD0RC_1RE1RG_0RF---_0LA0LF_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9550_03 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LD0LC_1LE1LG_0LF---_0RA0RG_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_0RD0RC_1RE1RG_0RF---_0LA0LG_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9550_04 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LD0LC_1LE1LG_0LF---_1LA0RA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_0RD0RC_1RE1RG_0RF---_1RA0LA_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9550_05 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LD0LC_1LE1LG_0LF---_1RA0RA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_0RD0RC_1RE1RG_0RF---_1LA0LA_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9550_06 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LD0LC_1RE0LA_0RF---_1LG0RD_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_0RD0RC_1LE0RA_0LF---_1RG0LD_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9550_07 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LD0LC_1RE0LA_0RF---_1RG0RD_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_0RD0RC_1LE0RA_0LF---_1LG0LD_0LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9550_08 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LD0LC_1RE0LA_0RF---_1RG0RD_0RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_0RD0RC_1LE0RA_0LF---_1LG0LD_0LB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9550_09 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LF0RD_0RB1LE_0LF---_1RD0LA_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9550_10 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LF0RD_0RB1LE_0LF---_1RD0LA_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9550_11 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LF0RD_0RB1LE_0LF---_1RD0LA_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9550_12 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LF0RD_0RB1RE_0LF---_1RD0LD_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_9550_13 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LF1RD_1LC0RE_1LC0RA_1RA0LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_9550_14 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LG1LD_0RA0RB_1LF---_0RB1LA_0LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.
