(* SBC7_18719.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18719) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18719_00 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RA0LD_1RE0LA_0RA---_0RC1LE_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18719_01 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RA0LD_1RE0LA_0RA---_0RC1LG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18719_02 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RA0LD_1RE0LA_0RA---_0RC1RA_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_18719_03 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RA0LD_1RE0LA_0RF---_0RC0LF_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18719_04 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RA0LD_1RE0LA_0RF---_0RC1RA_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18719_05 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RB0RD_0RB1LE_0LF---_1LA0LB_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18719_06 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RC1RD_1LA0RE_0RB0LD_1LA0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18719_07 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RC1RD_1LA0RE_0RB0LD_1LA0LF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18719_08 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RC1RD_1LA0RE_0RB0LF_1LA0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18719_09 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RC1RD_1LA0RE_0RB0LF_1LA0LF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18719_10 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RC1RD_1LE0RE_0RB0LF_1LA0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18719_11 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RC1RD_1LE0RE_0RB0LF_1LA0LF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18719_12 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RC1RD_1LF0RE_0RB0LD_1LA0LF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18719_13 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RC1RD_1LF0RE_0RB0LF_1LA0LF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18719_14 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RD0LB_0LB1RE_1RF1RA_0RC0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
