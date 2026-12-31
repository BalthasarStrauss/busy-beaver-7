(* SBC7_16603.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16603) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16603_00 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RA0LD_1LB1RB_0RC0RF_1RG0RD_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16603_01 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RA0LD_1LB1RB_0RC0RF_1RG0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_16603_02 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RC0LD_1LE1LC_1RA1RF_0LA1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_16603_03 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RC0LD_1LE1LC_1RA1RF_1RB1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=01 *)
Lemma sbc7_16603_04 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RC1LD_1LA0RG_1RA1RF_0LA0RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=01 *)
Lemma sbc7_16603_05 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RC1LD_1LA0RG_1RA1RF_0LG0RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=01 *)
Lemma sbc7_16603_06 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RC1LD_1LA0RG_1RA1RF_1LD0RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=01 *)
Lemma sbc7_16603_07 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RC1LD_1LA0RG_1RA1RF_1RB0RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16603_08 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1RE0LA_0RF0LA_---1RG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_16603_09 : ~halts (TM_from_str "1RB1RA_1LC0RF_---0LD_0RD1LE_1LF0LD_1RA1RG_0LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16603_10 : ~halts (TM_from_str "1RB1RA_1LC0RF_---1RD_1LF1LE_0RF0LD_1RA0LG_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16603_11 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LD0LB_1LE0RB_1RA---_1LC0RG_1RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16603_12 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LD0LB_1LE0RF_1RA---_1LC0RG_1RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_16603_13 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LD0LD_0LE1LG_1RF---_1RA0LG_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_0RD0RD_0RE1RG_1LF---_1LA0RG_1RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C F [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_16603_14 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LD0LD_1LE1LG_1RA---_1RA0LG_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_0RD0RD_1RE1RG_1LA---_1LA0RG_1RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C F [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.
