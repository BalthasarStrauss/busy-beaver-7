(* SBC7_19031.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19031) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19031_00 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LG0LD_1RA0LE_0LF0RB_0RA1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19031_01 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LG0LD_1RA0LE_0LF0RG_0RA1RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19031_02 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LG0LD_1RA0LE_0LF0RG_0RA1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19031_03 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RD0LD_1RA0LE_0LF0RG_0RA1RB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19031_04 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RF0LD_1RA0LE_0LF1RG_0RB1RB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19031_05 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA1RG_0RF1LG_0LA0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19031_06 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA1RG_0RF1LG_0RD0LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19031_07 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA1RG_0RF1LG_0RD0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19031_08 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA1RG_0RF1LG_1LA0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19031_09 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA1RG_0RF1LG_1LE0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19031_10 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA1RG_0RF1LG_1LG0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19031_11 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA1LD_0RA0RG_0RB1LF_0LB0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19031_12 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LC0LD_1RA0LE_0LF1RG_0RA1RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19031_13 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD0LC_1RA1RA_0LF0LG_1LE---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD0RC_1LA1LA_0RF0RG_1RE---_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19031_14 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LF0LD_0RE0LB_0LF1RG_1RA0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
