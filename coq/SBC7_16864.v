(* SBC7_16864.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16864) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16864_00 : ~halts (TM_from_str "1RB1RD_1LC0RD_1RA1LC_0RE0LE_1LF0LC_1RG0RF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_16864_01 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RD1LC_0RA0LE_0LF0RD_0LG---_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A D [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16864_02 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RF0LD_0RE0LD_1LF1RC_1LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16864_03 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RF1RD_0RE0LD_1LF1RC_1LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=1 *)
Lemma sbc7_16864_04 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RG0LD_1RA1LF_1RD1RF_0LA0RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=1 *)
Lemma sbc7_16864_05 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RG0LD_1RA1LF_1RF1RD_0LA0RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16864_06 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LA0RD_0RE0LD_1LC1RF_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16864_07 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LA0RD_0RE0LD_1LC1RF_0RC0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16864_08 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LA0RD_0RE0LD_1LC1RF_0RC0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16864_09 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LA0RD_0RE0LD_1LC1RF_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16864_10 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LA0RD_0RE0LD_1LC1RF_0RC1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16864_11 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LA0RD_0RE0LD_1LC1RF_0RC1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16864_12 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LA0RD_0RE0LD_1LC1RF_0RC1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16864_13 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LA0RD_0RE0LD_1LC1RF_0RC1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16864_14 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LA0RD_0RE0LD_1LC1RF_0RC1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
