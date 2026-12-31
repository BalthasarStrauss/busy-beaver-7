(* SBC7_18348.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18348) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18348_00 : ~halts (TM_from_str "1RB0LC_0LC0RE_1RE1LD_0LC1RA_0RF1LG_1LB1RC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18348_01 : ~halts (TM_from_str "1RB0LC_0LC0RE_1RE1LD_0LC1RA_0RF1LG_1LD1RC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18348_02 : ~halts (TM_from_str "1RB0LC_0LC0RF_0RE0LD_1RE1LB_1LA0RG_1LB1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18348_03 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA0LD_0LE0RF_1RC---_1RG0LD_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18348_04 : ~halts (TM_from_str "1RB0LC_0LC0RF_1RD0LD_1RE1LB_1LA0LB_1RC0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18348_05 : ~halts (TM_from_str "1RB0LC_0LC0RF_1RF1LD_0RD0LE_1LA---_1RG0RF_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18348_06 : ~halts (TM_from_str "1RB0LC_0LC0RF_1RF1LD_0RD0LE_1LA0RC_1RE0LG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18348_07 : ~halts (TM_from_str "1RB0LC_0LC0RF_1RF1LD_0RD0LE_1LA0RC_1RE0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18348_08 : ~halts (TM_from_str "1RB0LC_0LC0RF_1RF1LD_0RD0LE_1LA0RC_1RE1LG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18348_09 : ~halts (TM_from_str "1RB0LC_0LC0RF_1RF1LD_0RD0LE_1LA0RC_1RE1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [1] [1] [0;1] [1] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18348_10 : ~halts (TM_from_str "1RB0LC_0LC0RF_1RG1LD_0RD0LE_1LA0RC_1RE---_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18348_11 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LD1RD_1RE0LF_1LD0RA_0RB0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18348_12 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LD1RD_1RE0LF_1LD0RA_0RB0LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18348_13 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LD1RD_1RE0LF_1LD0RA_1LD0LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18348_14 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LD1RD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
