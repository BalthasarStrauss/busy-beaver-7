(* SBC7_15177.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15177) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15177_00 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LA0LC_0LE0LB_1RD0RF_1RA---_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15177_01 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LD0LC_1RE0LC_1LA0RF_1RA---_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_15177_02 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LE0LD_1RA0LB_1LF1LF_1RB0RB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A E [1] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15177_03 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LE1LD_0RE1LE_1LF0RF_1RA0LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LD_1RE1RD_0LE1RE_1RF0LF_1LA0RC_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15177_04 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LG0LD_0LE0LB_1RF0RC_0RA0RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_15177_05 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA0LD_1RA1LE_0RF0LB_0RE1LF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_15177_06 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA0LD_1RA1LE_0RF1LE_0LB0LE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_15177_07 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA0LD_1RA1LE_1RF0LB_---1LG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15177_08 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RB1RD_1RA1LE_0RF0LE_0LB0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15177_09 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RC1RD_1RA1LE_0RF0LD_0LB0LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15177_10 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RC1RD_1RA1LE_0RF0LD_0LB0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15177_11 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RC1RD_1RA1LE_0RF0LD_1RG0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15177_12 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RD0LB_0LA0RE_0RF1LG_---1LB_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15177_13 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RD0LB_0LA1RE_1RF0RG_---0RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15177_14 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RE0LD_0RE1RF_0LB0RA_1LE---_0LE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
