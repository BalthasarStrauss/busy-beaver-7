(* SBC7_10438.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10438) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10438_00 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RC---_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10438_01 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RC---_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10438_02 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RC---_1RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10438_03 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RC---_1RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_10438_04 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0RA_1RC0LE_1LF0LC_0RC1LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_10438_05 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0RB_1LF0LE_0RA1LD_0LB0LA_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_10438_06 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0RB_1LF0LE_0RA1LD_0LB0LA_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10438_07 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD1RA_0LB0LE_---0RA_0RC1RG_0LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat G C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10438_08 : ~halts (TM_from_str "1RB1LG_1RC0RG_0RD---_1RE0LG_1LF0RB_0LA0RA_0LF0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_10438_09 : ~halts (TM_from_str "1RB1LG_1RC0RG_1LD0RE_0LF0LE_1RB0LC_1LG---_0RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10438_10 : ~halts (TM_from_str "1RB1LG_1RC0RG_1LD1RF_1LE0LD_1RC0RA_1LC0LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LG_1RD1LF_1RE0RD_1LC0LA_1RC0RE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_10438_11 : ~halts (TM_from_str "1RB1LG_1RC0RG_1RD---_0RE0LF_1LF1RB_1LA0RA_0LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LG_1LD---_0LE0RF_1RF1LB_1RA0LA_0RD1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10438_12 : ~halts (TM_from_str "1RB1LG_1RC0RG_1RD0LD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10438_13 : ~halts (TM_from_str "1RB1LG_1RC0RG_1RD0LF_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10438_14 : ~halts (TM_from_str "1RB1LG_1RC0RG_1RD0LF_1RE0RA_1LC0RA_1LC0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
