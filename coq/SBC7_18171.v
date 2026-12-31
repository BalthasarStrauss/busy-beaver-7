(* SBC7_18171.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18171) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18171_00 : ~halts (TM_from_str "1RB---_0LC1LF_1LA0RD_1RE0LC_0RC0RE_1RC0LG_1LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18171_01 : ~halts (TM_from_str "1RB---_0LC1RA_1LF0RD_1RE1LG_1RC0RE_1RB0LD_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18171_02 : ~halts (TM_from_str "1RB---_0LC1RA_1RD0LD_0RE1LB_1LB1RF_0RG0LB_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18171_03 : ~halts (TM_from_str "1RB---_0LC1RA_1RD0LD_0RE1LB_1LF1RG_0LC0RD_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18171_04 : ~halts (TM_from_str "1RB---_0LC1RA_1RD0LD_0RE1LF_1LC1RG_0LC0RD_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18171_05 : ~halts (TM_from_str "1RB---_0LC1RA_1RD0LD_0RE1LF_1LF1RG_0LC0RD_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_18171_06 : ~halts (TM_from_str "1RB---_0LC1RA_1RG0LD_0RE1LF_1LF1RC_0LB1LG_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C A [0] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18171_07 : ~halts (TM_from_str "1RB---_0LC1RB_1RD0LD_0RE1LB_1LB1RF_0RG1RA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18171_08 : ~halts (TM_from_str "1RB---_0LC1RB_1RD0LD_0RE1LB_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18171_09 : ~halts (TM_from_str "1RB---_0LC1RC_1LD0LC_1RE0RG_1LG0RF_1RD1RA_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18171_10 : ~halts (TM_from_str "1RB---_0LC1RC_1RD0LD_0RE1LB_1LB1RF_0RG1RA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18171_11 : ~halts (TM_from_str "1RB---_0LC1RC_1RD0LD_0RE1LB_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18171_12 : ~halts (TM_from_str "1RB---_0LC1RC_1RG1LD_0RD0LE_1LF0RC_1LA0LC_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18171_13 : ~halts (TM_from_str "1RB---_0LC1RD_0LF1RD_0RE0RA_1LC1RF_1RB0LG_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18171_14 : ~halts (TM_from_str "1RB---_0LC1RD_1LD0LC_1RE0RG_1LG0RF_1RD1RA_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
