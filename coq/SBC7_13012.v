(* SBC7_13012.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13012) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13012_00 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LF_1RE0RA_1LF0RC_1LG0LF_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13012_01 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LG_0RE1RA_1LF0RA_0LB0LE_1LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C A [1] [0] [0;0] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_13012_02 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1LF_0RE0RF_1LB0LA_0LC0LB_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C D [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_13012_03 : ~halts (TM_from_str "1RB---_0RC0RA_0LD1RG_1LE0LB_0LF1LE_1RB0LB_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_0RD1LG_1RE0RB_0RF1RE_1LB0RB_1LC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_13012_04 : ~halts (TM_from_str "1RB---_0RC0RA_0LD1RG_1LE0LB_0LF1LE_1RB1RC_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_0RD1LG_1RE0RB_0RF1RE_1LB1LC_0RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13012_05 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RE_0LE0RB_1RA1RF_0LF0LG_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A B [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13012_06 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RE_1LE0LF_1RA1RD_1LG0LF_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13012_07 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RG_0LE0RB_1RA0LF_1LD0LF_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [0] [0] [0;1;0] [0] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_13012_08 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE0RG_0LF0RD_1RG1RC_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_13012_09 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RE_0LE0RF_1RA1LF_0LD1LG_0RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13012_10 : ~halts (TM_from_str "1RB---_0RC0RB_0RD1RE_0LE1RG_1LF0RC_1RC0LF_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13012_11 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RE_1RE0LD_0RF1RC_0LC1RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_13012_12 : ~halts (TM_from_str "1RB---_0RC0RC_0RD0LA_1RE1RF_0LF0RA_1LG1LC_1LB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_13012_13 : ~halts (TM_from_str "1RB---_0RC0RC_0RD0LA_1RE1RF_0LF0RA_1LG1LC_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_13012_14 : ~halts (TM_from_str "1RB---_0RC0RC_0RD1LA_1RE1RF_0LF0RA_1LG1LC_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.
