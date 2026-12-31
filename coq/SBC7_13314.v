(* SBC7_13314.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13314) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13314_00 : ~halts (TM_from_str "1RB0LB_1LC---_1RF0LD_1LE1RD_0RF0RA_1RG1RF_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13314_01 : ~halts (TM_from_str "1RB0LB_1LC---_1RG0LD_0LE0RF_0RF0LB_1RG0LA_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_1LG0RD_0RE0LF_0LF0RB_1LG0RA_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=- *)
Lemma sbc7_13314_02 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RD1RC_1LE0RG_---0LF_0LD1LA_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13314_03 : ~halts (TM_from_str "1RB0LB_1LC0LD_0LE1RA_0LE1LF_1RF1LG_0RG---_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RD_0RE1LA_0RE1RF_1LF1RG_0LG---_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13314_04 : ~halts (TM_from_str "1RB0LB_1LC0LD_0LG1LA_---1LE_1LF1LB_1RG1RC_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RD_0RG1RA_---1RE_1RF1RB_1LG1LC_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13314_05 : ~halts (TM_from_str "1RB0LB_1LC0LD_0RB1LD_1LA1RE_0RF---_1RG1LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RD_0LB1RD_1RA1LE_0LF---_1LG1RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13314_06 : ~halts (TM_from_str "1RB0LB_1LC0LD_1LF0RD_0LG0RE_0RC1LA_0LG---_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RD_1RF0LD_0RG0LE_0LC1RA_0RG---_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13314_07 : ~halts (TM_from_str "1RB0LB_1LC0LD_1RD1RA_1LE0RF_1RC1LG_1RE---_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RD_1LD1LA_1RE0LF_1LC1RG_1LE---_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B E [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13314_08 : ~halts (TM_from_str "1RB0LB_1LC0LE_0LD1LC_1RA1RG_---1RF_1RG0RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13314_09 : ~halts (TM_from_str "1RB0LB_1LC0LE_0LD1LC_1RD1RE_0RA0RF_1RE0RG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_13314_10 : ~halts (TM_from_str "1RB0LB_1LC0LE_0LF1LD_1LE0RE_0RA0RG_0RG---_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B E [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13314_11 : ~halts (TM_from_str "1RB0LB_1LC0LE_0RB0LD_1LA0RG_0RF1RE_1LD1RF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RE_0LB0RD_1RA0LG_0LF1LE_1RD1LF_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13314_12 : ~halts (TM_from_str "1RB0LB_1LC0LE_0RF1LD_1LA---_0RF1RE_1RG0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RE_0LF1RD_1RA---_0LF1LE_1LG0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13314_13 : ~halts (TM_from_str "1RB0LB_1LC0LE_0RG1LD_1LA---_0RF1RE_0RA0LC_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RE_0LG1RD_1RA---_0LF1LE_0LA0RC_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_13314_14 : ~halts (TM_from_str "1RB0LB_1LC0LE_1LE0RD_---1RE_1RF1LA_1RC0RG_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RE_1RE0LD_---1LE_1LF1RA_1LC0LG_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G A B [0] [1] [1;1;0] [1] [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [0;1;1;1] 15000%N. Qed.
