(* SBC7_14792.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14792) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14792_00 : ~halts (TM_from_str "1RB0RD_1RC0RG_0LD---_0RB1LE_1RB1RF_0RG1LF_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14792_01 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LA0LF_0RB1LE_0LC0RF_1RA0LD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G F [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14792_02 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LA0RA_0LE1LD_0RF1LE_0LA0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14792_03 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LA0RD_0RG1RE_0LF---_0RC0LD_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_14792_04 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LC0LD_0LF1LE_1LF0LD_1RA1RF_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [0] [1] [1;0;1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14792_05 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD0LA_1RE0LE_1RF0LF_1RC0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_14792_06 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD1RF_0LF1RE_---0RC_1RA1LB_0LB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14792_07 : ~halts (TM_from_str "1RB0RD_1RC0RG_1RD0LD_0RE1RF_1LF1RA_0LC0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14792_08 : ~halts (TM_from_str "1RB0RD_1RC0RG_1RD0LF_1RE0RA_1LC0RA_1LC0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_14792_09 : ~halts (TM_from_str "1RB0RD_1RC1LA_0RD0RD_1LE1RB_1LF0LE_0LB0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RA_0LD0LD_1RE1LB_1RF0RE_0RB0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100 d1=101 d1a=- *)
Lemma sbc7_14792_10 : ~halts (TM_from_str "1RB0RD_1RC1LA_1RD0LF_1LE0RG_---1LC_0RG0LC_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B A [0] [1] [0] [1] [1;0;0] [1;0;1] [1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14792_11 : ~halts (TM_from_str "1RB0RD_1RC1LA_1RD0LG_0RE0RG_1LF1RA_0LC---_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_14792_12 : ~halts (TM_from_str "1RB0RD_1RC1LA_1RD0RC_1LB0LE_1LF1RG_1LB1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C D [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14792_13 : ~halts (TM_from_str "1RB0RD_1RC1LC_0LB1RD_1RG0LE_---0LF_1LB1RF_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14792_14 : ~halts (TM_from_str "1RB0RD_1RC1LC_0LD1RD_1RG0LE_---0LF_1LB1RF_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
