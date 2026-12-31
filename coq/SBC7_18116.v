(* SBC7_18116.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18116) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18116_00 : ~halts (TM_from_str "1RB---_1LC1RC_0RF0LD_1LE1LC_1RF0LG_1RB0RA_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18116_01 : ~halts (TM_from_str "1RB---_1LC1RC_1RD0RB_0RE0LD_1LF1RG_0LC0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18116_02 : ~halts (TM_from_str "1RB---_1LC1RD_0RD0LC_0LE0RA_0LF0RC_1RG0LG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18116_03 : ~halts (TM_from_str "1RB---_1LC1RD_0RD0LC_0LE0RA_0LF0RC_1RG0LG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18116_04 : ~halts (TM_from_str "1RB---_1LC1RD_0RD0LC_0LE0RA_1LF0RC_1RD1RG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18116_05 : ~halts (TM_from_str "1RB---_1LC1RD_1RF0LD_0RE0LB_0LB0RF_1RG1RA_1RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18116_06 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LC_1RA1RE_0RG0RF_1RB0RD_1LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18116_07 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LC_1RA1RE_0RG0RF_1RB0RD_1LC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18116_08 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LC_1RA1RE_0RG0RF_1RB0RD_1LE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18116_09 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LC_1RA1RE_1RG0RF_1RB0RD_1LG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18116_10 : ~halts (TM_from_str "1RB---_1LC1RE_0LF0RD_0RC1LA_1RD0LG_1RG0LE_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18116_11 : ~halts (TM_from_str "1RB---_1LC1RE_0LF0RD_0RE1LE_0LC0RA_1RG0LG_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18116_12 : ~halts (TM_from_str "1RB---_1LC1RE_0RA1RD_1LF1LE_0RG0LD_1RG0LC_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18116_13 : ~halts (TM_from_str "1RB---_1LC1RE_1LF0RD_0RE1LE_0LC0RA_1RE1RG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18116_14 : ~halts (TM_from_str "1RB---_1LC1RE_1RB0LD_1LC0RG_1RF1RG_0RC0RE_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
