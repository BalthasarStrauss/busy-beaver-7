(* SBC7_14936.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14936) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14936_00 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_1RA1LG_0LF---_0RA0LF_0RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14936_01 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_1RA1RG_1RB---_0RA0LF_0RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14936_02 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_1RE1LC_0LG0RB_0RG0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=101111 d1=101011 d1a=1 *)
Lemma sbc7_14936_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD1LB_1LE1LG_0RB0LB_0RA0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD1RB_1RE1RG_0LB0RB_0LA0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B B C [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;0;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_14936_04 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD1RC_1RB0LE_0RG0LC_1RA---_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C A F [0] [1] [0;1;0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14936_05 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE0LD_1LB0RG_1RB1LG_0RA1RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A B [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_14936_06 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE1LD_0RE0LC_0LF1RC_0RA1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_14936_07 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_0RB1LC_0LC1LE_0RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_14936_08 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_1LB1LG_---0RA_1RG0LD_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [0] [1;0;1] [0] [0;1;1;1;0;0] [1;1;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14936_09 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_1LC1RB_1LA---_0RC0RG_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14936_10 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_1LC1RB_1LA---_0RC0RG_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14936_11 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_1LC1RD_1LA---_0RC0RG_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14936_12 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_1LE0LG_0LF0LD_0RA0RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14936_13 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_0LB0LG_0LF1LD_0RA0RC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14936_14 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_0LB0LG_1RB1LD_0RA0RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
