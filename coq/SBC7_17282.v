(* SBC7_17282.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17282) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17282_00 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD1RA_0LE---_1RB0LF_0RC0LG_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17282_01 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD1RA_0LE---_1RF0LF_0RC0LG_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17282_02 : ~halts (TM_from_str "1RB1RG_0RC1LA_0LD0RE_1RE0LG_0RF---_1LC1RB_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17282_03 : ~halts (TM_from_str "1RB1RG_0RC1LB_0LD0RF_0RE0LG_1LF1LC_0LA1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RB_0RD0LF_0LE0RG_1RF1RC_0RA1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17282_04 : ~halts (TM_from_str "1RB1RG_0RC1LB_0RD0RD_1LE1RB_0LF---_0LA0LE_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RB_0LD0LD_1RE1LB_0RF---_0RA0RE_0RG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17282_05 : ~halts (TM_from_str "1RB1RG_0RC1LC_0LD0RB_1RE0LA_0RF0LE_1LA1RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17282_06 : ~halts (TM_from_str "1RB1RG_0RC1LC_0RD0LB_1LE1RB_0LF---_0LA0LE_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RC_0LD0RB_1RE1LB_0RF---_0RA0RE_0RG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17282_07 : ~halts (TM_from_str "1RB1RG_0RC1LD_0LD---_0LE0RF_1RF1LD_0RA0LA_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17282_08 : ~halts (TM_from_str "1RB1RG_0RC1LD_0LD0RB_1RE0LA_0RF0LE_1LC1RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17282_09 : ~halts (TM_from_str "1RB1RG_0RC1LD_0LD1RA_0RE0RF_1LF0LB_0LA0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17282_10 : ~halts (TM_from_str "1RB1RG_0RC1LD_0LD1RA_0RE0RG_1LF0LD_0LA---_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_17282_11 : ~halts (TM_from_str "1RB1RG_0RC1LD_0RD1RE_0LE0LA_0LF0LB_1LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RD_0LD1LE_0RE0RA_0RF0RB_1RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17282_12 : ~halts (TM_from_str "1RB1RG_0RC1LD_1LA---_1RA0LE_0RD1LF_0LC0RA_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17282_13 : ~halts (TM_from_str "1RB1RG_0RC1LD_1LA1RE_---0LE_0RF1LA_0LA0RB_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17282_14 : ~halts (TM_from_str "1RB1RG_0RC1LD_1LA1RE_---0LE_0RF1LA_0LA0RB_0LE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
