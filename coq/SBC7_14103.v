(* SBC7_14103.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14103) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14103_00 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RG_0LA0RC_0RD1RE_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14103_01 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RG_0LA0RC_0RD1RE_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14103_02 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RG_0LA0RC_0RD1RE_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14103_03 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RG_0LA0RC_0RD1RE_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14103_04 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RG_0LA0RF_0RD1LE_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14103_05 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RG_0LA0RF_0RD1RE_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14103_06 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD0LB_1LE1RF_0LA0RG_1RG0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14103_07 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD0RB_1LE1RF_0LA0RA_1RG0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14103_08 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD0RG_1LE1RA_0LF1LB_1LC1LE_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14103_09 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD1RE_1LE1RA_0RA---_1RG0LC_1LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14103_10 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD1RG_1LE1RA_0LA0RE_0RD0LC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14103_11 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD1RG_1LE1RA_0LA0RF_1RD0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14103_12 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD1RG_1LE1RA_0RA0LA_1RD0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14103_13 : ~halts (TM_from_str "1RB0LF_0LB1RC_1LD0RG_1RD1LE_0RA1RF_0LC0RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E C [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14103_14 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD---_0LE0RA_0RC1RF_1LA0LG_0LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
