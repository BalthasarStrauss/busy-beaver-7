(* SBC7_18190.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18190) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18190_00 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0LD_1LC0RE_0RF0LB_1RG1LA_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18190_01 : ~halts (TM_from_str "1RB---_1LC0RC_0LE1LD_0RE0RF_0RF0LB_1RG1RB_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18190_02 : ~halts (TM_from_str "1RB---_1LC0RC_0RD1RD_1RG1RE_1LF0LE_1LA0LE_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G B [0] [1] [1;0;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18190_03 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1RE0LB_0LF0RA_1RA1LG_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18190_04 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1RE0LG_0LF0RA_1RA1LC_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18190_05 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1RE0LG_0LF0RA_1RA1LD_1LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18190_06 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1RE0LG_0LF0RA_1RA1LD_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18190_07 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1RE0LG_0RF0LB_0LA1RD_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18190_08 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1RE0LG_0RF0LB_0LA1RD_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18190_09 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1RE0LG_0RF0LB_0LG1RD_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18190_10 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1RE0RG_0LF0RA_1LD0RE_1LA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18190_11 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_0LE0LB_1RF1RB_1LG0RA_1RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18190_12 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0LB_1RF0LD_0LG0RA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18190_13 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0LB_1RF0LD_1LG0RA_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18190_14 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0LB_1RF0RG_0LG0RA_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
