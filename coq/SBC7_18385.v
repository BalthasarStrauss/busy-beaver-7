(* SBC7_18385.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18385) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18385_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LB_1LA0RB_1RA0RF_0RC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18385_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LB_1LA0RD_1RA0RF_0RC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18385_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LC_0RB1RB_1RF1RA_0RG0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18385_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LC_0RB1RB_1RF1RA_1RG0RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18385_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LC_0RB1RB_1RF1RA_1RG0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18385_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LC_0RB1RG_1RF1RA_0LE0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18385_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LC_0RB1RG_1RF1RA_1RB0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18385_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LC_0RB1RG_1RF1RA_1RC0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18385_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LC_0RB1RG_1RF1RA_1RG0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18385_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LD_1LA0RB_1RA0RF_0RC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18385_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LD_1LA0RD_1RA0RF_0RC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18385_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LD_1LA0RF_1RA1RC_1LA0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18385_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LD_1LA0RF_1RA1RC_1LG0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18385_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LD_1LA0RG_1RA0RF_0RC0RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=1111 d1=1110 d1a=1 *)
Lemma sbc7_18385_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LD_1LE0LB_1RF0LF_0RA1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E G [1] [1] [0] [1] [1;1;1;1] [1;1;1;0] [0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.
