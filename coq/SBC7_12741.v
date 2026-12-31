(* SBC7_12741.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12741) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_12741_00 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LG_0RE0RF_1LF1RA_0LG1RD_0LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C A [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12741_01 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0LE_1LE0RE_0LF1LA_1RC1LG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_0LD0RE_1RE0LE_0RF1RA_1LC1RG_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12741_02 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0LF_1LE1LF_0LA0RD_0LB0RF_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_1LD0RF_1RE1RF_0RA0LD_0RB0LF_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12741_03 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0RG_0RE0LD_1LF1RA_0LC0RD_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12741_04 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1RE_0LC0RD_0RF0LE_1LG1RA_1LC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D A [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12741_05 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1RG_0RE0LD_1LF1RA_0LC0RD_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12741_06 : ~halts (TM_from_str "1RB---_1RC1RA_0LD0RF_1LE1RD_1RB1LC_0RG0LC_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_12741_07 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RF_1RB0LE_0LC1LF_0RD0RG_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12741_08 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RG_1RB0LE_1LD0LF_0LC1LD_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_12741_09 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0RG_0LE0LE_1RG1LF_0LG0LD_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [1] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12741_10 : ~halts (TM_from_str "1RB---_1RC1RC_0RD0RC_1RE1LF_1LD0RA_1RG0RB_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E C [1] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_12741_11 : ~halts (TM_from_str "1RB---_1RC1RC_0RD1RC_1RE1RF_0LF0RA_1LG1LG_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D B [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12741_12 : ~halts (TM_from_str "1RB---_1RC1RC_1RD1LA_1LE0RE_1LG0LF_1LE0RC_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E C [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12741_13 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_0LF0LE_1LA1LC_0RA1RA_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12741_14 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RC_0LE1LB_0LG0LF_1LE0RC_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LE_1RD1LC_0RE1RB_0RG0RF_1RE0LC_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.
