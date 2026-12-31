(* SBC7_18718.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18718) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18718_00 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LA1RD_1LC0RE_1LC1RA_0RD1LC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18718_01 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD0LC_1RE1RB_0RF---_1RB0RE_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18718_02 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD0LC_1RE1RB_0RF---_1RB0RE_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18718_03 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LE1RD_0RB0RD_1LA0LB_0RC---_1LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18718_04 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LF0LD_0LE---_0RB0RE_1LA0LD_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18718_05 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LF1LD_0LE---_0RB0RE_1LA0LD_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18718_06 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA0LD_0LE0LA_1LC---_1RF1RA_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18718_07 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA1LD_1RC0RE_0RB0LF_1LA1RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18718_08 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA1LD_1RC0RE_0RB1LC_1LA1RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18718_09 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RF0LD_1RE0LA_0RA---_0RB1RA_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18718_10 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RF0LD_1RE0LA_0RF---_0RB1RA_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18718_11 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LA1RD_1LF1RE_1LA0RF_1RB0LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18718_12 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LE0LD_1RE0LA_0RF---_0RC1RA_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18718_13 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RA0LD_1RE0LA_0RA---_0RC0LF_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18718_14 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RA0LD_1RE0LA_0RA---_0RC1LE_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
