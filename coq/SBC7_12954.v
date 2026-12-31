(* SBC7_12954.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12954) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_12954_00 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RA_1LE1LA_0RF0LD_0LG1LF_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LA_1RE1RA_0LF0RD_0RG1RF_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D E [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_12954_01 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RA_1RE0LF_0RA1RF_1RC0LG_1LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A E [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12954_02 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LG_0LE1RA_1RG0RF_0LE1RB_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12954_03 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LG_0RE1RA_1RF0RF_0LC1RB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12954_04 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0RE_1LE1RG_0LG0LF_1LE0LB_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_12954_05 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1LD_1LE0RG_1RB0LC_1RE0RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12954_06 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1RA_1LE1RD_1RC0LD_1RB1RG_0LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12954_07 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RF_0LE1RB_1RG0LF_0RG1RD_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G C [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12954_08 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LC1RA_1LC1RD_0LG1RG_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12954_09 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1RE0RF_1LC1LB_1RG0LA_0LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_12954_10 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0RA_0LE0LG_1LB1LD_0LC0LF_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1LD0LA_0RE0RG_1RB1RD_0RC0RF_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C D [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12954_11 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RE_1RE1LC_0RF0LF_1LC1RB_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12954_12 : ~halts (TM_from_str "1RB---_0RC0RG_0LD1RA_1LE0LB_1RC0LF_1LE1RD_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12954_13 : ~halts (TM_from_str "1RB---_0RC0RG_0LD1RA_1LE0LB_1RC1LF_0RD1LF_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12954_14 : ~halts (TM_from_str "1RB---_0RC0RG_1LB0LD_1LE0LC_1RF0LC_1RA0RF_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F G [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.
