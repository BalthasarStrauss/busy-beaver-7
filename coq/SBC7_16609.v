(* SBC7_16609.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16609) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16609_00 : ~halts (TM_from_str "1RB1RA_1RC0LD_0LB1RE_0LA1LD_1RB0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16609_01 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RE_1LB0LD_1RF1RF_1LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16609_02 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RE_1LB0LD_1RF1RF_1RA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_16609_03 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RE_1LC0LB_1LG0RF_1RC---_1RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB0LE_1RC0RB_1RG0LF_1LC---_1LG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16609_04 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RF_1RF1LE_0LA0LD_0RE0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16609_05 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RE_0LA1LD_1RB0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16609_06 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RE_0LA1LD_1RB0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_16609_07 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RF_0LE0LB_1LC---_1RA1LG_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB1LF_0RE0RB_1RC---_1LA1RG_0LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D B [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_16609_08 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RF_1LE0LB_1LC---_1RA1LG_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB1LF_1RE0RB_1RC---_1LA1RG_1LC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B D [1] [0] [1] [0] [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16609_09 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD0RE_1LB1LD_1RF1RA_---0RG_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16609_10 : ~halts (TM_from_str "1RB1RA_1RC0LE_1LD0RF_0LA0LE_1RF1LD_0RD0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16609_11 : ~halts (TM_from_str "1RB1RA_1RC0LE_1LD0RF_0LA0LE_1RF1LD_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_16609_12 : ~halts (TM_from_str "1RB1RA_1RC0LF_0RD---_1RE0LF_1LB1LA_1LG1RC_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_16609_13 : ~halts (TM_from_str "1RB1RA_1RC0LF_0RD---_1RE0LF_1LB1RA_1LG1RC_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_16609_14 : ~halts (TM_from_str "1RB1RA_1RC0LF_0RD---_1RE0LF_1LD1RA_1LG1RC_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.
