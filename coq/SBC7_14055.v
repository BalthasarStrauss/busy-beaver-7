(* SBC7_14055.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14055) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14055_00 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LE0RD_0RB0LD_1RA1RD_0RC1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14055_01 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LE0RD_0RB0LD_1RA1RD_0RC1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14055_02 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LE0RD_0RB0LD_1RA1RD_0RC1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14055_03 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LE0RD_0RB0LD_1RA1RD_0RC1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14055_04 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LE0RD_0RB0LD_1RA1RD_0RC1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14055_05 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LE0RD_1RC0RB_0RF1LE_0RG1LA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14055_06 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LE0RD_1RC0RB_0RF1LE_1RG1LA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0110 d1a=- *)
Lemma sbc7_14055_07 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RA0LD_1LB1LG_0RF0LE_0RA0LF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14055_08 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RB1RD_0RB1LA_0LD1LE_0RC0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [1] [0;1] [1] [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0110 d1a=- *)
Lemma sbc7_14055_09 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RE0LD_1LB1LG_0RF0LA_0RA0LF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0110 d1a=- *)
Lemma sbc7_14055_10 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RE0LD_1LB1LG_0RF0LE_0RA0LF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14055_11 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RE1LD_0RA0RG_0LB0RD_1LC---_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14055_12 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RF0LD_1LE---_0RF1RF_0LG1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1LF0RD_1RE---_0LF1LF_0RG1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_14055_13 : ~halts (TM_from_str "1RB0LE_1LC1RG_---0LD_1RE0LF_1RA1RD_1LE1LC_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E A [0] [0] [0;1;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14055_14 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LD0LC_1LE1LF_0RD---_0LG0LB_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_0RD0RC_1RE1RF_0LD---_0RG0RB_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.
