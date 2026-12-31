(* SBC7_18574.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18574) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18574_00 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0LF_1LD0LC_1RA0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18574_01 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0LF_1LD0LC_1RA0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18574_02 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0LF_1LD0LC_1RA1RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18574_03 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0LF_1LD0LE_1RA0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18574_04 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0LF_1LD0LE_1RA0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18574_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0LF_1LD0LE_1RA1RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18574_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0RB_1LD0LC_1RA0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;1;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18574_07 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0RB_1LD0LC_1RA0LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18574_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0RB_1LD0LC_1RA0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;1;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18574_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0RB_1LD0LC_1RA0LE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18574_10 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0RB_1LD0LC_1RA1RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;1;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18574_11 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0RB_1LD0LC_1RA1RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18574_12 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0RB_1LD0LC_1RG0LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18574_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0RB_1LD0LC_1RG0LE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18574_14 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0RB_1LD0LC_1RG1RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.
