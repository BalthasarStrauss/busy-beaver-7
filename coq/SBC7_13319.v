(* SBC7_13319.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13319) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13319_00 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RA0RD_0RG0LE_1LF1LA_1RD---_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_1LA0LD_0LG0RE_1RF1RA_1LD---_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F B [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13319_01 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RC1RD_1RA1LE_0RF0LD_---1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13319_02 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RC1RD_1RA1LE_0RF0LD_0LB0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13319_03 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RC1RD_1RF1LE_0RF0LD_1RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13319_04 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RD0LB_0LA1RE_1RF0RG_0RC0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13319_05 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RD0LB_0LA1RE_1RF1RG_0RC0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13319_06 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RE0LD_1RA0RE_0LB0LF_---1LG_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13319_07 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RE0LD_1RE1LF_1RB0RA_0RF1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13319_08 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RE0LD_1RE1LF_1RB0RE_0RF1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13319_09 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RF0LD_1RA0LE_0RC0RF_0LA1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13319_10 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RF0LD_1RA0LE_0RC1RB_0LA1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13319_11 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RF0LD_1RA0LE_0RF0RG_1RG1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13319_12 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RF0LD_1RA0LE_0RF1RB_1RG1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13319_13 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RF0LD_1RA0RE_0LF---_1LG1RD_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_13319_14 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RG0LD_0RE0LF_1RA---_1LG0LC_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.
