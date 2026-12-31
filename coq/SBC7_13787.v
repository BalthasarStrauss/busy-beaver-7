(* SBC7_13787.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13787) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_13787_00 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RE_0LC1LE_0RA0RF_1RG0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13787_01 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RE_0RF1LC_0RA1LD_0LC0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13787_02 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RE_0RG1LC_0RA0RF_0LG---_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13787_03 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RE_0RG1LC_0RA0RF_0LG---_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13787_04 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RE_0RG1LC_1LD0RF_0LG---_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13787_05 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RE_1LA1LC_0RA0RF_0LG---_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13787_06 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RE_1LG1LC_0RG1RF_0LG---_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13787_07 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RE_1RF1LC_0RA0RF_0LG---_0LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13787_08 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RE_1RF1LC_0RA0RF_0LG---_0LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13787_09 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RE_1RF1LC_0RA0RF_0LG---_0LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13787_10 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_---0LE_1LA1RC_0RG1RB_0LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13787_11 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_---0LE_1LA1RC_1RG1RB_0LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13787_12 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_---0LE_1LA1RE_0RG1RB_0LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13787_13 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_---1LE_0RF0LD_0RG0LC_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13787_14 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_0LG1RE_0LE1LC_0RA0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.
