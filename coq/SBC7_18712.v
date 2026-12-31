(* SBC7_18712.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18712) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18712_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_1LA---_1LD1RG_1LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_1RA---_1RD1LG_1RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=1111 *)
Lemma sbc7_18712_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_1RE1LD_1RF0LG_---1RA_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B E [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18712_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_---0RB_1RG0LC_1LA1RC_1RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18712_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_---0RB_1RG0LC_1LA1RF_1RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18712_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_---0RB_1RG0LF_1LA1RC_1RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18712_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_---0RB_1RG0LF_1LA1RF_1RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18712_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_0RB1LA_1RC1RG_1LA1RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_18712_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA1LD_0LC---_1LC0RG_0LE0RA_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA1RD_0RC---_1RC0LG_0RE0LA_0LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18712_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LG0LD_1RE0LA_0RA1RG_0RC1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=00110 d1a=- *)
Lemma sbc7_18712_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LG0LD_1RE0LB_1RA0RD_---1RA_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [0] [1] [0;0;1;1;1] [0;0;1;1;0] [0;0;1;1;1] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18712_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA0LD_1RE0LA_0RA0LG_0RC1LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18712_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA0LD_1RE0LA_0RA0RG_0RC1LE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_18712_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RC0LD_1LE1LC_1RA1RF_0LD1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_18712_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RC0LD_1LE1LC_1RA1RF_1RG1RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_18712_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RC0LD_1LE1LC_1RA1RF_1RG1RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.
