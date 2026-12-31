(* SBC7_19111.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19111) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19111_00 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RG0LD_1LE0LB_1RA0LD_1RB---_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19111_01 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RG0LD_1LE0LB_1RA0LD_1RB---_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19111_02 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RG0LD_1LE0LD_1RA0LD_1RB---_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19111_03 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RG0LD_1LE0LD_1RA0LD_1RB---_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=010101 d1a=01 *)
Lemma sbc7_19111_04 : ~halts (TM_from_str "1RB0RF_1LC0RC_1LD0RD_1LF1LE_0LB1RG_1RD0RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LC_1RD0LD_1RF1RE_0RB1LG_1LD0LE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] [0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19111_05 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RA0LD_1LE1LG_1RB0LD_1RD---_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19111_06 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RA0LD_1LE1RG_1RB0LD_0RG---_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_19111_07 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RE0LD_1LB1LG_0LG0RA_1RE---_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LC_1LE0RD_1RB1RG_0RG0LA_1LE---_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19111_08 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RE0LD_1RE0LG_0RB0RF_1LG---_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LC_1LE0RD_1LE0RG_0LB0LF_1RG---_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19111_09 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RG0LD_0LE0LD_1RF1RB_0RA---_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19111_10 : ~halts (TM_from_str "1RB0RF_1LC0RD_---0LD_1LE0LB_1LF0LA_1RA0RG_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_---0RD_1RE0RB_1RF0RA_1LA0LG_0LE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [1;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;1;0;1;0] [1] [1;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19111_11 : ~halts (TM_from_str "1RB0RF_1LC0RD_---1RB_1RE0LF_1RF1LA_1LG1RA_0LD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A D [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19111_12 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LA1RD_0RE0LC_1LF1RA_0LG---_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19111_13 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LD0LC_1RC1LE_1RA1RG_0RA---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_19111_14 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LD0LC_1RE0LB_0RA---_1RG1RD_0RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E G [0] [1] [0;0;1] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.
