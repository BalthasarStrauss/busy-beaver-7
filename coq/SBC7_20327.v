(* SBC7_20327.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20327) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20327_00 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LC_1RB1LG_1LA0RA_---0RD_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD0RC_1LB1RG_1RA0LA_---0LD_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20327_01 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA0LD_1LA1LC_0RA0RG_1RB0LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20327_02 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA0LD_1LA1LC_0RA1RG_1RB0LD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20327_03 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA0LD_1LA1LC_0RA1RG_1RB0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_20327_04 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA0LD_1LE1LC_0RA1RG_1RB---_0LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20327_05 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RB0LD_1LC1RB_1RF---_0RC0RG_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20327_06 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RB0LD_1LC1RD_1RF---_0RC0RG_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20327_07 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RD0LB_---1RA_1LC0RA_1RG0LE_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20327_08 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RD0LB_---1RA_1LC0RA_1RG0LE_1LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20327_09 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RD0LB_0LA1RA_1LC1LA_---0RG_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G A [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20327_10 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RD0LB_0LG1RA_1LC1LA_---0RG_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G A [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20327_11 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RD0LC_0LB1RG_0LA0RF_0RD1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20327_12 : ~halts (TM_from_str "1RB1RF_1LC1RF_0LE0LD_0RC1LC_1RA0LB_1RG---_1LE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20327_13 : ~halts (TM_from_str "1RB1RF_1LC1RF_0LE0LD_0RD1LC_1RA0LB_1RG---_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_20327_14 : ~halts (TM_from_str "1RB1RF_1LC1RF_1RE0RD_0LC0LD_1LF0RG_0RC0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F G [0] [1] [0;0;1] [1] [1;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.
