(* SBC7_20394.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20394) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20394_00 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RC0LD_0LE1LC_1RF1RE_1RA0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20394_01 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RC0LD_0LE1LC_1RF1RE_1RA0RB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20394_02 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RC0LD_0LE1LC_1RF1RE_1RA1LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_20394_03 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RC0LD_0LE1RB_1LF1LA_0RA0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LC0RD_0RE1LB_1RF1RA_0LA0RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_20394_04 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RD0LD_0LE1RF_1LC0LF_0RA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_20394_05 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0LE---_1LF1LA_0RA0LB_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LE0RD_0RE---_1RF1RA_0LA0RB_0LC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F G [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_20394_06 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_1LC0LB_0LF0RA_1RA0RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D B A [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_20394_07 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_1LC0LD_0LF0RA_1RA0RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C A F [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20394_08 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_1LC1RB_1LB0RA_0RE1LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20394_09 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_1LC1RD_1LB0RA_0RE1LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20394_10 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_1LC1RD_1LD0RA_0RE1LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_20394_11 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_1LE0RG_0LB0RA_1RA0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20394_12 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_1RC0LB_1RF1LE_1RA1RB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20394_13 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE1LD_0RD0LB_0LB0RA_0RE1LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20394_14 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE1LD_0RD0LB_0LB0RA_0RE1LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
