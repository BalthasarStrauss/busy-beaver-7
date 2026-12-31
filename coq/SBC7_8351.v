(* SBC7_8351.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8351) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=25000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8351_00 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RD0RD_1RE1RA_1RF---_0LG1RA_0LD1LG") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat G A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 20000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=01 qR=10 d0=1001 d1=1010 d1a=- *)

(* SBC7B mir=True T0=25000 bsz=5 qL=10 qR=00 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8351_02 : ~halts (TM_from_str "1RB0RC_0LC1LC_0RE0LD_1RC1LF_1LA0RA_0LG---_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RC_0LE0RD_1LC1RF_1RA0LA_0RG---_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 5%nat B A F [1;0] [0;0] [0;1] [0;0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8351_03 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RF_0LE0RA_1RB0LB_0RG---_1RE1RC") c0.
Proof. solve_sbc7b_vm 25000%N 5%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 20000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8351_04 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD0LE_1LE1RG_0LB0LC_0LE---_0RA0RB") c0.
Proof. solve_sbc7b_vm 25000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 20000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=3 qL=1 qR=0 d0=01110 d1=11110 d1a=1 *)
Lemma sbc7_8351_05 : ~halts (TM_from_str "1RB0RD_0LC1LG_1RD1LC_1RF0RE_0RB0RB_1RA1RA_0LB---") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat C E B [1] [0] [0;0;1;1] [0] [0;1;1;1;0] [1;1;1;1;0] [0;0;1;1;1] [1] [0;0] 20000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_8351_06 : ~halts (TM_from_str "1RB0RD_0RC0LC_1LD1RG_0LE0LA_1LB1RF_1RC---_0RB1RF") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat B B G [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 20000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8351_07 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0LB_0LE1LG_1RA0LF_1LE1RF_1RC---") c0.
Proof. solve_sbc7b_vm 25000%N 2%nat F B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 20000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=00 qR=11 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8351_08 : ~halts (TM_from_str "1RB0RD_0RC0RF_1LD1RA_0LE---_1RG0LF_0RC0LG_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0;0] [1;1] [1;0] [1;1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=10 qR=11 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8351_09 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LE0RD_0RF0LB_1RF0RG_0RB0LA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1;0] [1;1] [1;0] [1;1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=25000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_8351_10 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LD0RF_1RG1RB_0LF0RA_1LF0LC_---1RA") c0.
Proof. solve_sbc7_vm 25000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 20000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=00 qR=00 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8351_11 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD1LG_0LA1RB_0LF0LD_1LC0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD1RG_0RA1LB_0RF0RD_1RC0LD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A D [0;0] [0;0] [1;0] [0;0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8351_12 : ~halts (TM_from_str "1RB0RE_0RC0RE_1LD1RG_0LA1RE_0LF---_0LB0RB_0RD1RD") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 20000%N. Qed.

(* SBC7 mir=False T0=25000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8351_13 : ~halts (TM_from_str "1RB0RE_0RC1LD_0LD1RG_0LA0RB_1LF---_0LG1RA_0RD1LF") c0.
Proof. solve_sbc7_vm 25000%N 6%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 20000%N. Qed.

(* SBC7B mir=False T0=80000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_8351_14 : ~halts (TM_from_str "1RB0RE_0RC1RG_1RD1LE_0LC---_1RF1LF_1LA0LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 80000%N 2%nat A B G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 20000%N. Qed.
