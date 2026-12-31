(* SBC7_16334.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16334) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16334_00 : ~halts (TM_from_str "1RB1LE_1RC1RD_1RD0RG_1LE1RE_0RC0LF_0LA0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_16334_01 : ~halts (TM_from_str "1RB1LE_1RC1RE_0RD0RG_1LE0RB_0LF---_1LG0LD_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_16334_02 : ~halts (TM_from_str "1RB1LE_1RC1RE_0RD1RC_1LE0RB_1LB0LF_---1LG_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16334_03 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD1LA_0LG0RB_0RF0LE_0RC0LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C F [0] [0] [1;0] [0] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_16334_04 : ~halts (TM_from_str "1RB1LE_1RC1RE_1RD0LG_1LB---_0LC1LF_0LE0LA_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LE_1LD0RG_1RB---_0RC1RF_0RE0RA_1RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16334_05 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD---_1RA1LD_1RG0LD_1RE0RG_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16334_06 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD0RF_1LA1RD_---0RF_0RG0LC_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_16334_07 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD1RG_1LA0RC_1LC0RD_0RE---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LF_0RD1LG_1RA0LC_1RC0LD_0LE---_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D C [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16334_08 : ~halts (TM_from_str "1RB1LE_1RC1RF_0RD0LC_1LE1RG_0LB0RF_0LC0RC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16334_09 : ~halts (TM_from_str "1RB1LE_1RC1RF_0RD0LC_1LE1RG_0LB0RG_0LC---_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16334_10 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD---_1RA1LD_1RG0LD_1RE0RG_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16334_11 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RG_1RD1RA_0RB0LA_0LG---_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=00 d1=01 d1a=11 *)
Lemma sbc7_16334_12 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0LC_1LA---_1LA0LF_0RB0LG_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [1] [0] [1] [0] [0;0] [0;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=00 d1=01 d1a=11 *)
Lemma sbc7_16334_13 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0LC_1LA---_1LA0LF_0RB0LG_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [1] [0] [1] [0] [0;0] [0;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_16334_14 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0LC_1LA---_1RF0LF_0RB0RG_1LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.
