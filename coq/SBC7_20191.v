(* SBC7_20191.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20191) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20191_00 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD1RG_1RF0LE_1LD1LF_0LC0RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20191_01 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LD0LE_1RG1LC_0RB1LF_0RD---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20191_02 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA1LD_0LG0LC_1RF---_1LD1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20191_03 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA1LD_0RE0LC_1RF0RG_1LD1RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20191_04 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA1LD_0RE0LC_1RF0RG_1LD1RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20191_05 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA1LD_0RG0LC_1RF---_1LD1RD_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20191_06 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD---_0RF0LE_1LA1LD_1RG0RC_1LD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20191_07 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LA1RE_---0LC_1LD0RF_1RC1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20191_08 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LA1RE_---0LC_1LD0RF_1RC1RG_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20191_09 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LD0RF_---0LE_1LA1RC_1RE1RG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20191_10 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LD0RF_---0LE_1LA1RC_1RE1RG_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20191_11 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LD1LG_1LE0RA_0LB1RE_1LC---_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_1RD1RG_1RE0LA_0RB1LE_1RC---_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20191_12 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LD1RD_0RF0LE_1LA1LD_1RC0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20191_13 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LD1RD_0RF0LE_1LA1LD_1RC0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20191_14 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LD1RG_1RB0LE_1LA1LD_1RC---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
