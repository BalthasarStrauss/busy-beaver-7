(* SBC7_16902.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16902) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16902_00 : ~halts (TM_from_str "1RB1RD_1RC1LB_0RD1LE_0LE1RF_0LB0RC_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16902_01 : ~halts (TM_from_str "1RB1RD_1RC1LC_0LD1RF_1RG0RE_1LA0RG_---0LB_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_16902_02 : ~halts (TM_from_str "1RB1RD_1RC1LC_1LD0RC_0RA1RE_1LF0LE_0LG0RB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C D [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_16902_03 : ~halts (TM_from_str "1RB1RD_1RC1LC_1LD0RC_0RA1RE_1LF0LE_0LG1LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C D [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_16902_04 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LB---_0RG1RE_1LG0LF_1RC1LE_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16902_05 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LB---_0RG1RE_1RG0LF_1LD1LE_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16902_06 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LB---_0RG1RE_1RG0LF_1RC1LE_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16902_07 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LD---_0RE1LE_0LG0RF_0RA0LB_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16902_08 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LD0LE_1RF1LC_0RB0LE_0RA0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16902_09 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LD0LE_1RG1LC_0RB0LF_0RB---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16902_10 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LD0RE_1RF1LC_0RG0LB_0RA0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16902_11 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LD0RF_1RF0LE_0RC1LA_0RG---_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16902_12 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LD0RG_1LF0RE_0RC0LD_1RC1LA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16902_13 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LD0RG_1LF0RE_0RC0LE_1RC1LA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_16902_14 : ~halts (TM_from_str "1RB1RD_1RC1LD_0RD0RC_0RE0LG_1LF1RF_1RB---_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C F [1] [0] [0;0;1] [0] [1;1;1;0;0;0] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;0] 15000%N. Qed.
