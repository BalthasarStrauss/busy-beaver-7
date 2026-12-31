(* SBC7_18709.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18709) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18709_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RA0RE_1RD0RG_1LC0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18709_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RA0RE_1RD1RA_1LC0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18709_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RA0RE_1RD1RA_1LC1LG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18709_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RA0RE_1RD1RG_1LC0RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [0] [1;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18709_04 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RA0RE_1RD1RG_1LC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18709_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RA0RE_1RD1RG_1LC1LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18709_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RA0RE_1RD1RG_1LC1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18709_07 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RA0RE_1RD1RG_1LC1LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18709_08 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LB_---0RE_1RB1LE_0LG0RA_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RB_---0LE_1LB1RE_0RG0LA_0LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18709_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LB_1RB0RE_1RF1RB_0LB0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RB_1LB0LE_1LF1LB_0RB0RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18709_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LF0LD_1RA1LE_0RE0LB_1RE1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18709_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LG0LD_1RA1LE_0RA0LB_1LC1RE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18709_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RA0LD_1RA1LE_0RA0LG_1LC1RE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18709_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RA0LD_1RA1LE_0RA1LG_1LC1RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18709_14 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RA0LD_1RA1LE_0RA1LG_1LC1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
