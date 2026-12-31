(* SBC7_18604.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18604) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18604_00 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RE_0LA1RA_1RA0RF_0LC0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18604_01 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RE_0LA1RA_1RA1LD_0RG0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18604_02 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RE_0LA1RA_1RF1LD_0LD0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18604_03 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RE_0LA1RG_1RA0LB_0RD0RF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18604_04 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RE_0LE1RA_1RB1LD_---0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18604_05 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RE_0LE1RA_1RB1LD_0RC0RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18604_06 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RG_0LA0RB_1RC1LD_0LA---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18604_07 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RG_0LA0RB_1RC1LF_0LA---_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18604_08 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RG_0LA0RB_1RC1LF_0LA---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18604_09 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0LA_1LA0RB_1LF---_1RF0LG_1RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [0] [1;0] [0] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18604_10 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0LG_1LA0RB_1LF---_1RC0LG_1RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [0] [1;0] [0] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18604_11 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0LG_1LA0RB_1LF---_1RF0LG_1RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [0] [1;0] [0] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18604_12 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0RE_1LA1RG_0LE1LA_---1LC_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18604_13 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RA_0LA0RE_0RF1LD_1LD0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18604_14 : ~halts (TM_from_str "1RB0LE_0RC1LG_0LD0RB_1RE0LA_0RF1LC_1LA1RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
