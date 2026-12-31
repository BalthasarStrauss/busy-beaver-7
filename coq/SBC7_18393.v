(* SBC7_18393.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18393) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18393_00 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD1LB_1RE0LG_0RF---_1RB0RE_1RG1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D E [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18393_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD1RC_1RE0LG_0RF---_1RB0RE_1RG1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D E [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18393_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RB1LF_1RA1RE_0RD0RG_0LC1LF_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_18393_03 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RD0LE_1LE1RF_1LA0RG_---0RB_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_18393_04 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RD0LE_1LE1RF_1LA0RG_---0RB_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18393_05 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA---_1RE1RF_1LA1LE_0RA0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18393_06 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_0LE0RD_1RF0RE_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18393_07 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_0LE1RA_0RB0RF_1RG---_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18393_08 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_0LE1RA_1RF0RE_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18393_09 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_0LE1RF_1RF0RE_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18393_10 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_0LE1RG_0RB0RF_1RG---_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18393_11 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_1LE1RA_0RB0RF_---1RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18393_12 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_1LE1RF_---0RD_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18393_13 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_1LE1RF_0RD0RD_1RB0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18393_14 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_1LE1RF_1LG0RD_1RB0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
