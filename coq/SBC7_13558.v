(* SBC7_13558.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13558) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13558_00 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA1RC_1LE---_1RF0RF_1RC1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13558_01 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA1RC_1LE---_1RF0RF_1RG1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13558_02 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD0RA_0RC0LE_1RG0LF_1LE0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13558_03 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD0RA_0RG1LE_1RC0LF_1LE1RF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13558_04 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD0RA_0RG1LE_1RG0LF_1LE1RF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13558_05 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD0RA_1RE0LA_1RA1RF_1LG---_0LE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;1] [1] [0;1;1;0] [1;1;1;0] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=101 d1a=- *)
Lemma sbc7_13558_06 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD0RA_1RG1LE_0RG1LF_1LD1LB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [1] [0] [1;1] [0] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13558_07 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD0RE_0RG1LE_1RG0LF_1LE1RF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13558_08 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD1LB_0RG1LE_1RG0LF_1LE1RF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13558_09 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD1RF_0LF1LE_0RA0LC_0RB0LG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13558_10 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD1RF_0LF1LE_0RA1LE_0RB0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13558_11 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD1RF_0RG1LE_1LB1LF_0RA0RC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_13558_12 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD1RF_1RE1LA_1RB0RE_0LA1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E D [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_13558_13 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD1RF_1RE1LA_1RB0RE_0LA1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E D [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13558_14 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD1RG_0RF1LE_1LB0LC_---0RE_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
