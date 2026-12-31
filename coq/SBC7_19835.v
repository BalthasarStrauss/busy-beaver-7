(* SBC7_19835.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19835) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19835_00 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD0RA_1RB0LA_0RE0LF_1LD0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19835_01 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD0RA_1RE0LA_0RE0LF_1LD0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19835_02 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD0RA_1RF0LA_0RE0LC_---0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19835_03 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD0RA_1RF0LA_0RE0LC_---0RG_1RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19835_04 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD0RA_1RF0LA_0RE0LC_0RB0LG_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19835_05 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD0RA_1RF0LA_0RE0LC_0RD0RB_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19835_06 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD0RA_1RF0LA_0RE0LF_1LD0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19835_07 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD0RA_1RG0LA_0RE0LF_1LD---_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19835_08 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD0RE_0LB0LA_1LF1RB_1LD0LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RG_1RD0LE_0RB0RA_1RF1LB_1RD0RF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19835_09 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD0RF_0LB1LA_1LB---_0RD1RC_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RG_1RD0LF_0RB1RA_1RB---_0LD1LC_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19835_10 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD1RC_1LE0RB_0LA0LF_---1LG_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19835_11 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD1RC_1LE0RB_1LB0LF_---1LG_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19835_12 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD1RC_1LE0RB_1RB0LF_---1LG_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19835_13 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD1RC_1LE0RB_1RF0LF_---1LG_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19835_14 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0LF_1RE1LD_0LC1RG_0RA1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
