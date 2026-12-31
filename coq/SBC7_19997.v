(* SBC7_19997.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19997) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19997_00 : ~halts (TM_from_str "1RB1RA_0LC---_1RD0LD_0RE1LF_1LF1RG_0LC0RD_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19997_01 : ~halts (TM_from_str "1RB1RA_0LC---_1RD0LD_0RE1LG_1LB1RF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19997_02 : ~halts (TM_from_str "1RB1RA_0LC---_1RF0LD_0LE0RC_1LF0LE_1RG0LC_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC---_1LF0RD_0RE0LC_1RF0RE_1LG0RC_1RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E C [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19997_03 : ~halts (TM_from_str "1RB1RA_0LC0LC_0RF1LD_0LE0RC_1RF1LA_1RG---_1RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G D [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19997_04 : ~halts (TM_from_str "1RB1RA_0LC0LF_0LD1LB_1RE0LE_0RA0LG_1RG0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B A [0] [1] [1;0;0] [1] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_19997_05 : ~halts (TM_from_str "1RB1RA_0LC0LG_1RF1LD_0LE1RB_1LC1LB_1LC0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC0RG_1LF1RD_0RE1LB_1RC1RB_1RC0LA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19997_06 : ~halts (TM_from_str "1RB1RA_0LC0RD_1RD0LD_0RE1LF_1LF1RG_0LC---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19997_07 : ~halts (TM_from_str "1RB1RA_0LC0RD_1RD0LD_0RE1LG_1LB1RF_0RB0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19997_08 : ~halts (TM_from_str "1RB1RA_0LC0RE_1LD1RC_0RC1LE_1RA0RF_1RG0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_19997_09 : ~halts (TM_from_str "1RB1RA_0LC0RE_1LG1LD_0RB0LD_1LF0LB_0RA---_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC0LE_1RG1RD_0LB0RD_1RF0RB_0LA---_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B D [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_19997_10 : ~halts (TM_from_str "1RB1RA_0LC0RF_0RA1RD_1LE0LB_1LC0LD_1RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_19997_11 : ~halts (TM_from_str "1RB1RA_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_19997_12 : ~halts (TM_from_str "1RB1RA_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19997_13 : ~halts (TM_from_str "1RB1RA_0LC0RF_1LD1RC_0RC0LE_1RF0RG_1RA0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19997_14 : ~halts (TM_from_str "1RB1RA_0LC0RF_1RF0LD_0RE1LB_1LB1RG_0RE---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
