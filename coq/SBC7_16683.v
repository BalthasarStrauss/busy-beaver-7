(* SBC7_16683.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16683) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16683_00 : ~halts (TM_from_str "1RB1RC_0LC---_1RE0LD_1LC1LE_0LG0RF_1RA1RC_0LG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_16683_01 : ~halts (TM_from_str "1RB1RC_0LC---_1RE0LD_1LC1LE_0LG0RF_1RA1RC_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16683_02 : ~halts (TM_from_str "1RB1RC_0LC---_1RE1LD_1RA0LF_1RD0RG_0RC1LF_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16683_03 : ~halts (TM_from_str "1RB1RC_0LC---_1RE1LD_1RA0LF_1RD0RG_0RC1LF_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16683_04 : ~halts (TM_from_str "1RB1RC_0LC---_1RF0LD_0RE0LG_1LB1LG_0LG0RD_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16683_05 : ~halts (TM_from_str "1RB1RC_0LC---_1RF0LD_0RE0LG_1LB1LG_0RE0RD_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16683_06 : ~halts (TM_from_str "1RB1RC_0LC---_1RF0LD_0RE0LG_1LB1LG_0RE0RD_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16683_07 : ~halts (TM_from_str "1RB1RC_0LC---_1RF0LD_0RE0LG_1LB1LG_0RE0RD_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16683_08 : ~halts (TM_from_str "1RB1RC_0LC---_1RF0LD_0RE0LG_1LB1LG_0RE0RD_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_16683_09 : ~halts (TM_from_str "1RB1RC_0LC---_1RF0LD_0RE1LG_1RC0RA_1LC1RD_1LF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F D A [1] [1] [1;0;1] [1] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16683_10 : ~halts (TM_from_str "1RB1RC_0LC---_1RG1LD_1LE1RE_1RF0LC_0RA0RA_1RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G C [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16683_11 : ~halts (TM_from_str "1RB1RC_0LC---_1RG1RD_0LE0LG_1RA0LF_1LE1RF_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16683_12 : ~halts (TM_from_str "1RB1RC_0LC0LA_0RD0LC_1LE1RF_1LA---_0RG0RE_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16683_13 : ~halts (TM_from_str "1RB1RC_0LC0LA_0RD0LC_1LE1RF_1LA---_0RG1RE_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16683_14 : ~halts (TM_from_str "1RB1RC_0LC0LA_0RD0LC_1LE1RF_1LA0RC_0RE0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
