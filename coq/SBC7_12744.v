(* SBC7_12744.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12744) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_12744_00 : ~halts (TM_from_str "1RB0LA_0RC0RA_1RD0LD_1LE0LB_0LG1LF_1LB0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D B [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_12744_01 : ~halts (TM_from_str "1RB0LA_0RC0RA_1RD0LG_1LE0LB_1LC1LF_1LB0RB_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D B [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12744_02 : ~halts (TM_from_str "1RB0LA_0RC0RF_0LD1RE_1LA0RB_0RD1RG_0LG1RE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12744_03 : ~halts (TM_from_str "1RB0LA_0RC0RF_0LD1RE_1LA0RB_0RD1RG_1LG1LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12744_04 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_0LE0RA_1RB0LF_0RC1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_12744_05 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_0LE0RA_1RF0LB_1LD0RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12744_06 : ~halts (TM_from_str "1RB0LA_0RC1LE_0LD1RF_1LE---_1RC0LA_0RG---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12744_07 : ~halts (TM_from_str "1RB0LA_0RC1LE_0LD1RF_1LE0LA_1RC0LA_0RG---_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12744_08 : ~halts (TM_from_str "1RB0LA_0RC1LE_0LD1RF_1LE1LF_1RC0LA_1RD0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12744_09 : ~halts (TM_from_str "1RB0LA_0RC1RC_0LD1RE_1LA1LF_1RD1RG_1LE0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12744_10 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA---_0RF0LC_1RG0RB_0LG1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_12744_11 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RB_0RF0RF_0LF1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F D [0] [0] [1;0;1;0] [0] [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_12744_12 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RB_1LC0RF_1LA1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F D [0] [0] [1;0;1;0] [0] [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12744_13 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LC_0RC1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12744_14 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0RD_0RC1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
