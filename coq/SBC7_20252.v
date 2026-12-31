(* SBC7_20252.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20252) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_20252_00 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LE0LD_1LB1LC_1RF1RE_---1RA_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20252_01 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LF0LD_0LE---_1RD1LC_1RB0RE_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20252_02 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RA0LD_1LB1LC_1RF1LC_---1RA_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20252_03 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RA1LD_0RD0LB_1RF0RC_---0RC_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20252_04 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RA1LD_0RD0LB_1RF0RC_---0RC_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20252_05 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RA1LD_0RD0LB_1RF0RC_---1LA_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20252_06 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RA1LD_0RD0LB_1RF0RC_---1LA_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20252_07 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RD0LB_1RF0RE_0LC1RF_0RA0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20252_08 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RD0LC_0RE1LA_0LB1RF_0LA0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20252_09 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RD1LB_0RA0RA_1RC0RF_1LE0RD_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20252_10 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RD1LD_0RA1LF_0RG0LD_0LE---_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20252_11 : ~halts (TM_from_str "1RB1RE_1RC---_0LD0RA_0RF0LE_0RG1LC_1LB1LG_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D E [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20252_12 : ~halts (TM_from_str "1RB1RE_1RC---_0LD0RA_1RF0LE_0RG1LC_0RA1LE_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20252_13 : ~halts (TM_from_str "1RB1RE_1RC---_0LD0RA_1RF0LE_0RG1LC_0RA1LF_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20252_14 : ~halts (TM_from_str "1RB1RE_1RC---_0LD0RF_1RF0LE_0RG1LC_0RA1LF_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.
