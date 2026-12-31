(* SBC7_20208.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20208) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20208_00 : ~halts (TM_from_str "1RB1RE_0LC1RG_1LD1LB_0RA0LD_1RF---_1RC1RD_0LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20208_01 : ~halts (TM_from_str "1RB1RE_0LC1RG_1LD1LB_0RA0LD_1RF---_1RC1RD_1LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_20208_02 : ~halts (TM_from_str "1RB1RE_0LC1RG_1LE1LD_0RE0LC_1LF0RB_1RA0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1LG_1RE1RD_0LE0RC_1RF0LB_1LA0RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_20208_03 : ~halts (TM_from_str "1RB1RE_0LC1RG_1RF0LD_1RE1LF_1LF0RA_0RA0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [0] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20208_04 : ~halts (TM_from_str "1RB1RE_0RC---_0LD0RF_1LE0RB_0LG1RC_1RE0RD_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20208_05 : ~halts (TM_from_str "1RB1RE_0RC---_0LD0RG_1LE1RD_1RC0LF_0RC1LC_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_20208_06 : ~halts (TM_from_str "1RB1RE_0RC---_0LD0RG_1LE1RD_1RC0LF_0RF1LC_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G E [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_20208_07 : ~halts (TM_from_str "1RB1RE_0RC---_0LD0RG_1LE1RD_1RC0LF_1LE1LC_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G E [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20208_08 : ~halts (TM_from_str "1RB1RE_0RC---_0LD0RG_1LE1RF_1RC0LF_1LE1LC_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20208_09 : ~halts (TM_from_str "1RB1RE_0RC---_0RD0RB_1RE1RA_0LF0LG_0LA1LE_0LB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20208_10 : ~halts (TM_from_str "1RB1RE_0RC---_0RD1LA_1LE1RF_0LF0RB_1RG0LG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20208_11 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0RG_0RE1LA_1RC0LF_1LE1LC_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20208_12 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0RG_0RE1LG_1RC0LF_1LE1LC_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20208_13 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LG_0LE0RG_1RF0LF_0RC1LD_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_20208_14 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RA_0LE0LD_1RB0LF_1LB0LG_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD1LA_0RE0RD_1LB0RF_1RB0RG_1LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.
