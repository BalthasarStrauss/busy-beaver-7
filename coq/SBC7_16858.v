(* SBC7_16858.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16858) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_16858_00 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_0RE---_1RG1RA_0LG0RD_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B G [0] [1] [1;0] [1] [0;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16858_01 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RF1LD_0LE0LC_1LB0RC_0LG1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_1LF1RD_0RE0RC_1RB0LC_0RG1LA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=101010 d1a=- *)
Lemma sbc7_16858_02 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RA0LB_0RE---_1RF1RE_0LF1RC_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A E [0] [0] [1;0;1;0] [0] [1;1;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16858_03 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RA0RA_1LE0RF_1LB1LD_0LA0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_0LA0LA_1RE0LF_1RB1RD_0RA0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16858_04 : ~halts (TM_from_str "1RB1RD_1LC0LG_1LG0RA_1LE1RB_1RB0LF_1LB---_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1RG0LA_1RE1LB_1LB0RF_1RB---_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_16858_05 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RA0LB_0LE---_1RF0RE_1RC1RG_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G G E [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16858_06 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RA0LB_1RE---_1RF0LF_0RC0RD_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16858_07 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RA0RD_1RE0LE_1LF1RF_0RC0LB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16858_08 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0RA_0RC---_1LF1LC_0LB0LE_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE0LA_0LC---_1RF1RC_0RB0RE_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E E F [1] [0] [0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;0;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_16858_09 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0RA_0RC---_1LF1LC_0LB0LE_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE0LA_0LC---_1RF1RC_0RB0RE_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F B [0] [1] [1;0;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] [0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16858_10 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE1LD_0LB0RC_0RD0RF_0RA0RF_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F C [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_16858_11 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RG1RD_0LB0RE_0LF0RG_1LD---_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B G [0] [1] [1;0;1] [1] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_16858_12 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD0LC_0RE1LG_1RF---_0RA0LC_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_0RD0RC_0LE1RG_1LF---_0LA0RC_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C D [0] [1] [1;0] [1] [1;0;0;1] [1;0;0;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16858_13 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD0RA_0LE1RF_1RA1LC_0RG---_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [0;1;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16858_14 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD0RA_0LE1RG_1RF1LC_1RB0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [0;1;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.
