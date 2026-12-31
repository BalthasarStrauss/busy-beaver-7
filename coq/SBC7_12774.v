(* SBC7_12774.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12774) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12774_00 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LC1RA_1LC1RD_1RG0RG_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12774_01 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LC1RA_1LC1RE_1RG0RG_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_12774_02 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1RE0RA_1LC1LB_1RG1LC_1RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12774_03 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1RE1RA_1LC1RE_1RG0RG_1LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12774_04 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LG_1LE1RA_0LC1RB_1RE0RE_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_12774_05 : ~halts (TM_from_str "1RB---_0RC0RF_1RD1RB_0LE0LG_1LB0LF_1LD1RC_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_12774_06 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0LE_1LE0RA_1RD0LF_0LB0RE_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_0RD0RE_1RE0LA_1LD0RF_0RB0LE_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12774_07 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RE_1RE0LE_0RF1RC_1LC1RB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12774_08 : ~halts (TM_from_str "1RB---_0RC0RG_0LD1RA_1RC0LE_1LD1RF_1LD0LB_1RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12774_09 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0LD_1LE0RF_0LD0LF_1RA1RD_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12774_10 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1RE_0LE1RG_1LF0RC_1RC0LF_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_12774_11 : ~halts (TM_from_str "1RB---_0RC0RG_1LB0LD_1LE0LC_1RF0LC_1RA0RF_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A D [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=101 d1a=101 *)
Lemma sbc7_12774_12 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RE_1RE0LD_0LG1RF_1RC0LD_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C B [0] [0] [0] [0] [1;0;0] [1;0;1] [1;0;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_12774_13 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RF_0LE0RG_0LF0RD_1RA0LB_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12774_14 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LE_1LC1RA_0RF1RD_0LD1RB_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
