(* SBC7_14780.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14780) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=100111 d1=100110 d1a=1 *)
Lemma sbc7_14780_00 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LG0LD_1LE0RG_1LF---_0LC1LE_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_0RG0RD_1RE0LG_1RF---_0RC1RE_1LA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [1] [1;0;0] [1] [1;0;0;1;1;1] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_14780_01 : ~halts (TM_from_str "1RB0RD_1LC1RF_0RA1LD_0LE0LG_1LA0RC_1RD---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_0LA1RD_0RE0RG_1RA0LC_1LD---_1RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D D A [1] [1] [1;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14780_02 : ~halts (TM_from_str "1RB0RD_1LC1RF_0RE0RA_0RB0RG_0LF1LE_1RD0LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14780_03 : ~halts (TM_from_str "1RB0RD_1LC1RF_0RE1LD_0LC---_0RB1LG_1RE0LE_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14780_04 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LF1LD_1RE1LG_0RC0LA_0LD0LF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RF1RD_1LE1RG_0LC0RA_0RD0RF_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14780_05 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RA0LB_1LE---_1RF0RF_1LC1RG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14780_06 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RB0LD_1LE1RB_1RE1RC_0RG0RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14780_07 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RB0LD_1LE1RB_1RE1RC_0RG0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14780_08 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RB0LD_1LE1RB_1RE1RC_1RG0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14780_09 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RB0LD_1LE1RB_1RE1RC_1RG0RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14780_10 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD1LC_0RB1LE_1RB0LC_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14780_11 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD1LC_1LB0LE_---0LC_0RA0RG_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14780_12 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD1LC_1RA0LE_0RA0LC_0RG0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14780_13 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD1LC_1RA0LE_0RA0LC_0RG0RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14780_14 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD1LC_1RA0LE_0RA0LC_1RG0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
