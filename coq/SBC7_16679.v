(* SBC7_16679.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16679) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16679_00 : ~halts (TM_from_str "1RB1RC_0LA1RC_1RD0RG_1RE0LF_1LD---_0LG1LF_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16679_01 : ~halts (TM_from_str "1RB1RC_0LA1RD_0LB---_1RE0LG_0LF0RA_0RD1RG_1LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16679_02 : ~halts (TM_from_str "1RB1RC_0LA1RD_1LC0LD_1RE0LE_0RB0LF_0RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16679_03 : ~halts (TM_from_str "1RB1RC_0LA1RE_0LD0LG_1RD1RE_0RF---_1LG0RA_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16679_04 : ~halts (TM_from_str "1RB1RC_0LA1RE_0RD0LE_1LE1RB_0LF---_0RB1LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LE_0LD0RE_1RE1LB_0RF---_0LB1RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16679_05 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD0LF_---1LA_0RG1RB_1RB1LC_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E A [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16679_06 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD0RG_0LF0LE_0LC---_1RF0RC_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16679_07 : ~halts (TM_from_str "1RB1RC_0LA1RF_0RD---_1LE0RA_0LF0RD_0LG0LE_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16679_08 : ~halts (TM_from_str "1RB1RC_0LA1RF_0RD---_1LE0RA_0LF0RD_0LG0LE_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16679_09 : ~halts (TM_from_str "1RB1RC_0LA1RF_1LD0RE_1RE0LD_0RF1RG_0LC1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_16679_10 : ~halts (TM_from_str "1RB1RC_0LA1RF_1LD0RG_---1LE_1LA1LC_1RA1RF_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F C [1] [1] [1;0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16679_11 : ~halts (TM_from_str "1RB1RC_0LA1RF_1RD0LE_1LC0RA_1LC0LD_0LF0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16679_12 : ~halts (TM_from_str "1RB1RC_0LA1RG_0RD1RE_1LE1RF_0LF---_0RB0LC_0LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16679_13 : ~halts (TM_from_str "1RB1RC_0LA1RG_0RD1RE_1LE1RF_0LF0RC_0RB0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16679_14 : ~halts (TM_from_str "1RB1RC_0LA1RG_1RD---_0LE0RA_0RC1RF_1LG0LD_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
