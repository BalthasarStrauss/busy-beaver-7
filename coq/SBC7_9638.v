(* SBC7_9638.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9638) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_9638_00 : ~halts (TM_from_str "1RB1LE_1RC1RD_1RD0LC_0LA0RA_0LD1LF_1LA1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_1LD0RC_0RA0LA_0RD1RF_1RA1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_9638_01 : ~halts (TM_from_str "1RB1LE_1RC1RD_1RD0LC_0LA0RE_1RB1LF_0LD1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_1LD0RC_0RA0LE_1LB1RF_0RD1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_9638_02 : ~halts (TM_from_str "1RB1LE_1RC1RD_1RD0RG_1LE0RA_0RE0LF_0LB0LA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_9638_03 : ~halts (TM_from_str "1RB1LE_1RC1RD_1RD0RG_1LE1RE_0RC0LF_0LA0LB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9638_04 : ~halts (TM_from_str "1RB1LE_1RC1RD_1RD1LC_1LE1RF_1LG0LA_1RE0RD_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_9638_05 : ~halts (TM_from_str "1RB1LE_1RC1RE_0LD0RG_1LB1LA_0RF1LF_0RC0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_9638_06 : ~halts (TM_from_str "1RB1LE_1RC1RE_0RD0RC_1LE0RB_0LF---_1LG0LD_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_9638_07 : ~halts (TM_from_str "1RB1LE_1RC1RE_0RD1RC_1LE0RB_0LF---_0RB1LG_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_9638_08 : ~halts (TM_from_str "1RB1LE_1RC1RE_0RD1RG_1LE0RB_0LF0LA_1RG0LD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9638_09 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD---_1RA1LD_0RB0LD_1RE0RG_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9638_10 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD---_1RA1LD_0RB0LD_1RE0RG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_9638_11 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD0LA_1LA1RD_---0LC_0RG0RF_1RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9638_12 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD0LG_---0RE_1LF1RC_0LA0RC_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LF_0RD0RG_---0LE_1RF1LC_0RA0LC_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9638_13 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD0RA_1RA1LD_---0LD_0RB0RG_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9638_14 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD0RA_1RA1LD_---0LD_0RB0RG_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
