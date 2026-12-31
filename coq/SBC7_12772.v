(* SBC7_12772.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12772) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12772_00 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RF_0LE0RB_0RF1LC_0LA1LB_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LF_0RE0LB_0LF1RC_0RA1RB_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12772_01 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LE_0RE1RA_1LF0RA_0LB0LE_1LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C A [1] [0] [0;0] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_12772_02 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0LB_1RE0LF_1RG1RC_1LE0LG_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1RD0RB_1LE0RF_1LG1LC_1RE0RG_1RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G F [0] [0] [1;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_12772_03 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0LC_0LE1RG_1RG1LF_0LG1RG_0RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_12772_04 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RG_0LE0RB_1RA0LF_1LD0LF_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [0] [0] [0;1;0] [0] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_12772_05 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RG_0LE0RB_1RA0LF_1LD1RD_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [0] [0] [0;1;0] [0] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_12772_06 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE1RG_0LF0RD_1RG1LD_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_12772_07 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE1RG_1RD0LF_1RG1LD_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12772_08 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1RD_0RE0RA_0LF0LD_1LG1LB_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C B [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_12772_09 : ~halts (TM_from_str "1RB---_0RC0RC_0RD0LA_1RE1RF_0LF0RA_1LG1RF_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12772_10 : ~halts (TM_from_str "1RB---_0RC0RC_1LD0RG_0LE0LD_1RF0LF_1LE1LC_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LC_1RD0LG_0RE0RD_1LF0RF_1RE1RC_0RF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12772_11 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0LA_1LD1LE_0LG0LF_1LE0LD_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RA0RA_1RD1RE_0RG0RF_1RE0RD_1RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12772_12 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RE_0LE0RA_1RB0LF_0RG1LF_1LD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12772_13 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RE_0LE1RG_1RB0LF_0RC1LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_12772_14 : ~halts (TM_from_str "1RB---_0RC0RD_1RD0LG_1RE1RA_1LF1RA_1RA0LC_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D A [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;1;0] 15000%N. Qed.
