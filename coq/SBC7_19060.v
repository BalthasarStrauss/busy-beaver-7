(* SBC7_19060.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19060) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19060_00 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD0RA_1LB1LE_1RF1RB_0RG1LC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19060_01 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD0RG_0LB1RA_1LD1RB_0RC1LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=00110 d1a=- *)
Lemma sbc7_19060_02 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD0RA_1LF0LE_1RA0LC_0LB1LG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [0] [1] [0;0;1;1;1] [0;0;1;1;0] [0;0;1;1;1] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_19060_03 : ~halts (TM_from_str "1RB0RE_1RC0RA_0LD0LD_1LG1LA_---0RF_1RG0LC_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_0RD0RD_1RG1RA_---0LF_1LG0RC_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G D [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011110 d1a=- *)
Lemma sbc7_19060_04 : ~halts (TM_from_str "1RB0RE_1RC0RA_0LD0RA_1LE1LD_0RF0LG_---1LB_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_0RD0LA_1RE1RD_0LF0RG_---1RB_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;1;1] [0] [0;1;1;1;0;0] [0;1;1;1;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19060_05 : ~halts (TM_from_str "1RB0RE_1RC0RA_0RD0RA_0RE---_0LF1RB_1RE0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19060_06 : ~halts (TM_from_str "1RB0RE_1RC0RA_0RD0RA_1RE---_0LF1RB_1RE0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19060_07 : ~halts (TM_from_str "1RB0RE_1RC0RA_0RD1LE_0RE---_0LF1RB_1RE0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_19060_08 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD---_1LE0LD_1RB0LF_1LG1LD_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1LD---_1RE0RD_1LB0RF_1RG1RD_1RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D B [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19060_09 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD---_1LE0LG_1RB0LF_1LD1LD_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1LD---_1RE0RG_1LB0RF_1RD1RD_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19060_10 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD---_1LE0LG_1RB0LF_1LD1LD_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1LD---_1RE0RG_1LB0RF_1RD1RD_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_19060_11 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD0LE_1LC---_1RA1LF_0RC1LG_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_19060_12 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD0LF_0LA1RB_1LB1RG_0LD1LF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [1] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19060_13 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD0RA_0LA---_0LF1RB_1RE0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19060_14 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD0RA_1LB---_0LF1RB_1RE0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
