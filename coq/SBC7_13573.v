(* SBC7_13573.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13573) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13573_00 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_0LE0LA_1LF1LA_0RC1RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13573_01 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_0LE0LA_1LF1LE_0RC1RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_13573_02 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_0LE0LA_1RF0LF_0RC0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=0110 d1a=1 *)
Lemma sbc7_13573_03 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_0LF0LE_1LB0LC_1RG1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [0;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13573_04 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_0RE0LA_1LB1LF_0LE---_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13573_05 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_0RE0LD_0LF---_1LB0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13573_06 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_0RE0LD_1RF1LB_0LA1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_13573_07 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_0RF0LE_0LF0LC_1RF1RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_13573_08 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_0RF0LE_0LF0LC_1RF1RC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13573_09 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_0RF0LE_1LD0LC_0RC1LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13573_10 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_0RF0LE_1RF0LC_1LC1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13573_11 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_0RF1LE_0RA0LD_1RE0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13573_12 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_0RF1LE_0RA1RF_1LB0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_13573_13 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1LE0LA_1LF1LF_1RC0RC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B E [1] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13573_14 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1LE0LD_1RF0LD_0RD0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
