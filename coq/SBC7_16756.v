(* SBC7_16756.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16756) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16756_00 : ~halts (TM_from_str "1RB1RC_1LA0RC_1LF1RD_0RE0LG_1LA0RG_0LD---_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16756_01 : ~halts (TM_from_str "1RB1RC_1LA0RC_1RD1LD_0LE0RC_0LF0RA_1LC0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LC_1LD1RD_0RE0LC_0RF0LA_1RC0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16756_02 : ~halts (TM_from_str "1RB1RC_1LA0RC_1RD1RD_1RE0RB_0LF1RG_1RA0LE_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16756_03 : ~halts (TM_from_str "1RB1RC_1LA0RC_1RE1LD_1LA0LD_1RG0RF_0RB---_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16756_04 : ~halts (TM_from_str "1RB1RC_1LA0RC_1RF1LD_0RE0LD_0LB0LD_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16756_05 : ~halts (TM_from_str "1RB1RC_1LA0RC_1RF1LD_1RA0LE_1LA0LE_1RD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16756_06 : ~halts (TM_from_str "1RB1RC_1LA0RC_1RG1RD_1LE0RB_1RA0LF_0LE1RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16756_07 : ~halts (TM_from_str "1RB1RC_1LA0RD_---1LD_0RG0LE_1LF0RB_1RG0LE_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16756_08 : ~halts (TM_from_str "1RB1RC_1LA0RD_---1LD_0RG0LE_1LF0RB_1RG1RC_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_16756_09 : ~halts (TM_from_str "1RB1RC_1LA0RD_0LB1LC_0RE0RF_---1RD_0RG0RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E G [0] [0] [1;1;0] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16756_10 : ~halts (TM_from_str "1RB1RC_1LA0RD_0LF0RB_0RE---_1LC1RF_1RG0LG_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16756_11 : ~halts (TM_from_str "1RB1RC_1LA0RD_0RB1LD_1LE0RE_0LC0RF_0LC0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LD_0LB1RD_1RE0LE_0RC0LF_0RC0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16756_12 : ~halts (TM_from_str "1RB1RC_1LA0RD_0RB1LD_1RF0LE_1LA1LG_1RB0RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16756_13 : ~halts (TM_from_str "1RB1RC_1LA0RD_0RD0LC_1LB1RE_0RF0LC_1LA0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16756_14 : ~halts (TM_from_str "1RB1RC_1LA0RD_0RD0LC_1LB1RE_0RF0RB_1LA0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
