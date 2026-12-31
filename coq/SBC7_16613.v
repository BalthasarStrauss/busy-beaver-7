(* SBC7_16613.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16613) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16613_00 : ~halts (TM_from_str "1RB1RA_1RC1RE_1RD1LE_0LC---_0RA1RF_1RA0LG_1LE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16613_01 : ~halts (TM_from_str "1RB1RA_1RC1RE_1RD1LE_0LC---_0RA1RF_1RA0LG_1RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16613_02 : ~halts (TM_from_str "1RB1RA_1RC1RF_0RD0LE_0LE---_1LF1LG_0RA1RG_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16613_03 : ~halts (TM_from_str "1RB1RA_1RC1RF_0RD0RD_0LE---_1LF1LG_0RA1RG_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16613_04 : ~halts (TM_from_str "1RB1RA_1RC1RF_0RD1LF_0LE---_1LF1LG_0RA1RG_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16613_05 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD1RE_1RF0LC_1LD0RB_---0LA_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_16613_06 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD0LE_0LC---_1LG1LF_1LA0LE_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16613_07 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD0LE_0LC---_1LG1LF_1RA0LE_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16613_08 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD0LF_0LE---_1RA0LF_1LG1LE_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16613_09 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD0LF_0LE---_1RA0LF_1LG1LE_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16613_10 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD0LG_0LE---_1RA0LF_1LG1LE_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16613_11 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD1LG_0LE---_1RA0LF_1LG1LE_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_16613_12 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD1RC_1LE0RB_1RE0LF_1LA1LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_16613_13 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD1RC_1LE0RB_1RE0LF_1LA1LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16613_14 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD1RD_0LE---_1RA0LF_1LG1LE_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
